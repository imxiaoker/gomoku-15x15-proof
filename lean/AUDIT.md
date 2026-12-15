# Audit of the 19-ply lower bound and 33-ply upper bound

The tables use the section, definition and lemma numbers of the English
v2.2 paper, *A Formally Verified Proof That Black Wins 15×15 Freestyle
Gomoku Within 33 Plies*. The upper conclusion is `upper33 : Gomoku.Upper33`.
The joint theorem is `bounds19_33 : Lower19.Bounds19_33`.

Use this correspondence for references in the Lean comments.

| File and comment | v2.2 |
| --- | --- |
| `Gomoku/VCF.lean`: §4.1, Definition 4 | §3.3, Definition 4 |
| `Gomoku/VCF.lean`: Appendix A, Lemma 17 | Appendix A.2, Lemma 18 |
| `Gomoku/Default.lean`: Lemma 20 | Appendix A.4, Lemma 21 |
| `Gomoku/Classes.lean`: §3 | §3.1 |
| `Gomoku/Null.lean`: Lemma 5; `Gomoku/Soundness.lean`: Theorem 6; `Gomoku/Classes.lean`: Lemma 3 | unchanged |

## What the clean rebuild established

The [stage 5 Windows build](measure/stage5/clean/build.json) used source
`2ecbcf85b204cc6a8ffe0b98d1f45e0ec77da533`. All 86 Lean files, the
toolchain pin and the Lake manifest are unchanged from that build.
The [stage 6 check](measure/stage6/readme.json) reproduced the five
recorded audit outputs with LF line endings. The transcripts below are
from that full rebuild. The offline `--flow-check` exercises preparation
and one class only.

| Check | Evidence and result |
| --- | --- |
| Specification and source | [Source scan](tools/check_spec.py) verified `Gomoku/Spec.lean` and the 35 exact class templates. It counted 35 uses of `native_decide` across 86 Lean files. |
| Inputs | [Input records](measure/stage5/clean/inputs.json) and [readback records](measure/stage5/clean/embedded.json) cover 35 certificates and 151,058,618 bytes. The values read from the compiled constants agreed byte for byte. The offline script uses just the [35 fixed hashes](certificates.sha256). |
| Library declarations | [ClassAudit.lean](ClassAudit.lean) checked 786 theorems, including 699 in `Gomoku`. The 12 in `Pilot` and `Bench` are included in the total. |
| Separate entry points | [The local audit](tools/audit_local.py) loaded seven modules in isolation. It checked one additional local theorem, `openingLive`. |
| Class audits | Each of the separate N15 and H9 checks found 701 project theorems and one computation dependency. |
| Conclusion | [The final audit](tools/AuditUpper.lean) checked all 35 different representatives, the 35 class bounds used directly by `upper33` and the 38 transitive axioms. The [full list](README.md#expected-output-of-the-full-run) consists of three standard axioms and 35 native results. |

The executable specification of a class check is
`verifiedCheck w cert := decide (checkClass w cert = true)`.
The auditor reconstructs `w` from `Gomoku.reps` and checks that `cert`
is `Bench.unpack` applied to a nonempty string literal. It unfolds
`verifiedCheck` once, supplies the coordinates and certificate, rebuilds
the Boolean equality instance and compares expressions using `Expr.equal`.
It checks the computation axiom's name, module and type, the proof of
`checked` and the application of `verifiedClass_bound` in `bound`. This
tests precisely which proposition the native evaluation supplied.
Replaying the audit alone does not recompute the native results.

## English v2.2 paper and Lean declarations

Names omit the prefixes `Gomoku.` and `Gomoku.GKPC.` where unambiguous.
For example, N15 has zero-based row and column `(0, 13)`. Its
[module](Classes/N15.lean) proves the checker result for that literal and
then derives `∃ d, d ≤ 31 ∧ BW (classRoot (0, 13)) d`.

### Rules, strategy and reduction

| English paper | Lean source and correspondence |
| --- | --- |
| §2, board and windows | [Spec](Gomoku/Spec.lean) defines `Cell` and `Window.cell`. [Windows](Gomoku/Windows.lean) proves `window_count` (572), `mem_windows`, `windows_nodup` and `cell_injective`. |
| §2, positions and legal play | `Board`, `Position`, `empty`, `put` and `Live` describe a board, the turn and play on an empty cell. [Rules](Gomoku/Rules.lean) proves `same_future` and `five_iff_run`, including overlines. |
| §2, Definition 1 and §4.1 | `BW` recurses on a natural-number budget. Zero fails. Black needs a legal witness. White must have a move and every legal reply must leave a win for Black without completing a white five. On positions in progress this is the paper's predicate. |
| §2, strategy and monotonicity | `bw_iff_strategy` relates the predicate to strategy trees. `BW.succ` and `BW.mono` allow a larger budget. `BWz.pos` and `BWz.mono` handle signed budgets in the certificate rules. |
| §2, Definition 2 | `Upper33` is `BW empty 33`. This gives the upper inequality for the least winning distance. |
| §3.1, Lemma 3 | [Classes](Gomoku/Classes.lean) proves `reply_count`, `rep_count`, `orbit_cover` and `unique_rep`. Kernel decisions verify the finite tables. `class_symmetry` and `class_reduction` transfer the 35 bounds to all 224 replies. |
| §3.2 and §3.6 | [Certificate](Gomoku/Certificate.lean) defines the abstract graph, node bodies, references, white parts, well-formedness and acceptance. |

### Threats and implicit replies

| English paper | Lean source and correspondence |
| --- | --- |
| §3.3 and Appendix A.1, Lemma 13 | [Threats](Gomoku/Threats.lean) defines `FP` and `F4`. `five_iff_fp` characterizes a move completing a five. |
| A.1, Lemma 14(i)–(iii) | `fp_enemy`, `FP.keep` and `fp_outside_four` describe the effect of an enemy move, a friendly move elsewhere and a move outside the four points. |
| A.1, Lemma 15 (IMM) | `IMM`, `IMM_double` and `IMM_single` handle remaining winning points after a white reply. |
| A.1, Lemma 16 | [Symmetry](Gomoku/Symmetry.lean) proves `Sym.inj`, `Sym.onto`, `Sym.windows`, `Sym.five`, `Sym.fp`, `Sym.f4` and `Sym.bw` for the eight transformations. |
| §3.3, Definition 4 | [VCF](Gomoku/VCF.lean) defines `Candidate` and `VCF`. [Search](Gomoku/Search.lean) relates executable move generation and recursion to these predicates. |
| A.2, Lemma 17 | `VCF.mono` proves monotonicity in the depth. [Memo](Gomoku/Memo.lean) proves the cache invariants, with a full configuration check before reuse. |
| A.2, Lemma 18 (VCF) | `VCF_sound` converts a proof at depth `k` into a bound of `2k − 1` plies. |
| §3.4, Lemma 5 (NULL) and A.3, Definition 19 | [Null](Gomoku/Null.lean) defines `NullStep` and `NullLine`. `NullLine.unique` and `NULL` give a bound of `2k + 1` after an off-region white move. `step_ok`, `region_ok` and `evalLine_sound` justify the executable tests. |
| §3.5 and A.4, Definition 20 | [Default](Gomoku/Default.lean) defines `DEFOK`. [Replay](Gomoku/Replay.lean) and [Templates](Gomoku/Templates.lean) check the actual position at each template application. |
| A.4, Lemma 21 (DEF) | `DEF` proves the bound after White's move by induction on template depth. |

### Checking the graph and assembling the theorem

| English paper | Lean source and correspondence |
| --- | --- |
| §3.6 and §4.2 | [Parse](Gomoku/Parse.lean) and `parse_wf` connect the binary input to a well-formed abstract certificate. `ExactLayers.fp`, `ExactLayers.fourPoints`, `Models.fp` and `Models.four` connect the incremental masks to the threat predicates. |
| §3.6 and A.5, root | `Certificate.RootOK` and `rootTest_ok` check the stones, counts and absence of an existing five. `Certificate.start` gives the initial request. |
| A.5, R1 | `Request.localBoard` and `Models.localize` apply the inverse symmetry. A revisit must agree with the complete registered board. |
| A.5, R2 | `Visit` and `dfs_sound` require the node bound to fit the signed arrival budget on every visit. |
| A.5, R3 | `Visit.fresh`, `checkNode_ok` and `expand_ok` check and expand a node on its first visit. |
| A.5, nodes M, V and W | `Checked` and [NodeTest](Gomoku/NodeTest.lean) handle a specified black move, a VCF test or a white part, including the turn, depth cap and immediate-win case. |
| A.5, W0–W2 | `WhiteOK`, `checkWhite_ok` and `checkLine_sound` require an available safe reply set, a valid and affordable nonempty null line when supplied, and empty explicit points. |
| A.5, W3a | `children`, `jobs` and [schedule_ok](Gomoku/Schedule.lean) pass a budget reduced by one to each explicit child. |
| A.5, W3b | `Covered`, `resolve_ok` and `replay_ok` account for the other replies by IMM, NULL, VCF or DEF. `WhiteOK.sound` recovers the universal statement over white moves. |
| A.5, Step 1 | [Reach](Gomoku/Reach.lean) and [Soundness](Gomoku/Soundness.lean) use `Visit.links`, `Accepted.registered` and `Accepted.turnAt` to justify the registered live positions and turns. `all_ok` checks that every node was reached. |
| §3.6, Theorem 6 and A.5, Step 2 | `jobs_decrease` justifies induction. `Checked.sound`, `Accepted.each`, `Accepted.root` and `certificate_sound` give the node and root bounds. |
| §4.2 | [Checker](Gomoku/Checker.lean) proves `runCheck_sound` and `check_sound`. Acceptance implies a parse and an accepted certificate. The proof does not specify diagnostic codes. |
| §4.2 and Appendix B | `classTest_ok`, `checkClass_sound` and `verifiedCheck_sound` check black H8, white `w`, Black to move and a root bound at most 31. `verifiedClass_bound` concludes the class bound. |
| §4.3 | [Embed](Bench/Embed.lean) embeds the bytes. Each [class module](Classes/) supplies one `checked` and derives `bound`. [ReadEmbedded](tools/ReadEmbedded.lean) exports the constants for comparison after the build. |
| §4.4, Theorem 7 | [Upper](Upper.lean) checks the literal table against `reps` and applies `upper33_of_classes`. Adding the opening pair of moves gives `2 + 31 = 33`. |

### Lower bound and joint theorem

| Paper | Lean declarations and checks |
| --- | --- |
| §6.6, Theorem 8 | [BoardSpec](Lower19/BoardSpec.lean) defines ordinary and Maker–Breaker play on any subset of ℤ². [BoardResult](Lower19/BoardResult.lean) derives `lower19_mb`, `lower19_board` and `lower19_plane` from the same checked defence. |
| §6.6, 15×15 board | [Result19](Lower19/Result19.lean) proves `lower19` and `lower19_all`. [Square15](Lower19/Square15.lean) proves `Lower19.Square15.empty_iff` for every budget with no computation axiom. |
| §6.6, computation | [Audit19](LowerAudit/Audit19.lean) checks the type of the single lower computation axiom and the theorem dependencies. [AuditBoard](LowerAudit/AuditBoard.lean) checks the board statements and their dependencies. |
| §6.6, combined bounds | [Joint](Bounds19/Joint.lean) combines `lower19_all` and `upper33`. [AuditJoint](LowerAudit/AuditJoint.lean) checks all 36 distinct computation axioms and the joint conclusion. |

See the [reproduction commands](README.md#lower-bound-and-joint-theorem)
and the recorded [lower](LowerAudit/output/audit19.txt),
[board](LowerAudit/output/board.txt) and [joint](LowerAudit/output/auditJoint.txt) audits.

### Scope of the comparison

* A.5's odd-bounds remark concerns rewriting all the black-node bounds
  in a certificate. `black_even` concerns a position's winning budget.
  The certificate transformation is outside the formalization.
* A.6, Lemma 22, is proved by `Virtual.simulate` and
  [pass_iff](Gomoku/Pass.lean). The main theorem does not use passing.
  A.7, Proposition 23, on strategy stealing is outside the proof.
* The conventional checkers (§4.5), search (§5.2) and lower bounds
  (§6, Theorem 8 and Appendix D, Proposition 24) supply no premises to
  `upper33`.

## Clean-build transcripts

Each expandable block contains the recorded output. The file links
provide the same text independently of Markdown rendering. The final
audit includes all 35 native axiom types printed with `pp.all`.

<details>
<summary>Source scan and specification</summary>

[Open scan-finish.txt](measure/stage5/clean/scan-finish.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
~~~

</details>

<details>
<summary>Mathematics and executable checker</summary>

[Open math.txt](measure/stage5/clean/math.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
@IMM : ∀ {X : Board} {q : Cell},
  Live X →
    ¬HasFP X white →
      X q = none →
        (∃ p, FP X black p ∧ p ≠ q) → ¬Five (put X white q) white ∧ BW { board := put X white q, turn := black } 1
@VCF_sound : ∀ {X : Board} {k : Nat}, Live X → VCF X k → BW { board := X, turn := black } (2 * k - 1)
'openingLive' depends on axioms: [propext, Quot.sound]
'Gomoku.Upper33' depends on axioms: [propext, Quot.sound]
'Gomoku.window_count' does not depend on any axioms
'Gomoku.windows_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.mem_windows' depends on axioms: [propext, Quot.sound]
'Gomoku.cell_injective' depends on axioms: [propext, Quot.sound]
'Gomoku.window_endpoints' depends on axioms: [propext, Quot.sound]
'Gomoku.BW.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.five_iff_fp' depends on axioms: [propext, Quot.sound]
'Gomoku.fp_enemy' depends on axioms: [propext, Quot.sound]
'Gomoku.FP.keep' depends on axioms: [propext, Quot.sound]
'Gomoku.fp_outside_four' depends on axioms: [propext, Quot.sound]
'Gomoku.IMM' depends on axioms: [propext, Quot.sound]
'Gomoku.VCF.mono' depends on axioms: [propext, Quot.sound]
'Gomoku.VCF_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.put_comm' depends on axioms: [propext, Quot.sound]
'Gomoku.Live.afterWhite' depends on axioms: [propext, Quot.sound]
'Gomoku.Live.afterBlack' depends on axioms: [propext, Quot.sound]
'Gomoku.IMM_double' depends on axioms: [propext, Quot.sound]
'Gomoku.IMM_single' depends on axioms: [propext, Quot.sound]
'Gomoku.NullLine.unique' depends on axioms: [propext, Quot.sound]
'Gomoku.NULL' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.BWz.pos' depends on axioms: [propext, Quot.sound]
'Gomoku.BWz.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.BWz.whiteTurn' depends on axioms: [propext, Quot.sound]
'Gomoku.BWz.blackTurn' depends on axioms: [propext, Quot.sound]
'Gomoku.vcfDepth.bound' depends on axioms: [propext, Quot.sound]
'Gomoku.Basic.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.DEF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.cells_nodup' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.inj' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.onto' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.preserves_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Sym.windows' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.five' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.live' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.fp' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.f4' depends on axioms: [propext, Quot.sound]
'Gomoku.Sym.bw' depends on axioms: [propext, Quot.sound]
'Gomoku.five_iff_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.same_future' depends on axioms: [Quot.sound]
'Gomoku.bw_iff_strategy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.BW.succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.black_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Virtual.simulate' depends on axioms: [propext, Quot.sound]
'Gomoku.pass_iff' depends on axioms: [propext, Quot.sound]
Gomoku modules: 699 theorem declarations checked. No extra dependencies.
'Gomoku.Certificate.WF' does not depend on any axioms
'Gomoku.Checked' depends on axioms: [propext, Quot.sound]
'Gomoku.Visit' depends on axioms: [propext, Quot.sound]
'Gomoku.Accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.low_budget' does not depend on any axioms
'Gomoku.stones_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Certificate.RootOK.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.stones_put' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Counts.afterBlack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Counts.afterWhite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Counts.unique' depends on axioms: [propext, Quot.sound]
'Gomoku.Counts.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Checked.child' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Visit.stable' depends on axioms: [propext, Quot.sound]
'Gomoku.Visit.links' depends on axioms: [propext, Quot.sound]
'Gomoku.Accepted.registered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Accepted.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.WhiteOK.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Checked.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.jobs_decrease' depends on axioms: [propext, Quot.sound]
'Gomoku.Accepted.turnAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Accepted.each' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Accepted.root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.certificate_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.rep_count' does not depend on any axioms
'Gomoku.reply_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.reps_nodup' depends on axioms: [propext, Quot.sound]
'Gomoku.orbit_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.orbit_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.unique_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.Sym.fixed' depends on axioms: [propext, Quot.sound]
'Gomoku.class_symmetry' depends on axioms: [propext, Quot.sound]
'Gomoku.class_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.class_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.upper33_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.upper33_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.decodeCell_id' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.parse_wf' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.on_minus' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.on_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.mem_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.on_gather' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.has_iff' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.mem_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.marks_ext' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.need_put' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.need_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.need_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.through_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.spread_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.initial_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.ExactLayers.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.ExactLayers.block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.ExactLayers.fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.ExactLayers.fourPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.start_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.Models.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.Models.board' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.Models.fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.Models.four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.Models.turn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.pack_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.Models.localize' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.init_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.lookup_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.probe_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.Limits.learn_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.remember_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.trySome_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.requireAll_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.cached_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.classify_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.moves_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.tryMove_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.search_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.region_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.evalLine_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.evalLine_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.checkLine_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.checkLine_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.afterImm_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.pending_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.resolve_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.replay_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.checkWhite_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.isFive_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.rootTest_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.classTest_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.checkNode_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.schedule_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.expand_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.write_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.all_ok' depends on axioms: [propext, Quot.sound]
'Gomoku.GKPC.dfs_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.runCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.checkClass_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.verifiedCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gomoku.GKPC.verifiedClass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

</details>

<details>
<summary>Pilot and embedding modules</summary>

[Open pilot.txt](measure/stage5/clean/pilot.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
Pilot and Bench modules: 12 theorem declarations checked. No extra dependencies.
~~~

</details>

<details>
<summary>Isolated entry points</summary>

[Open local.txt](measure/stage5/clean/local.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
CheckGKPC declarations: 6, local theorems checked: 0 []
ReadGKPC declarations: 4, local theorems checked: 0 []
ScanRate declarations: 10, local theorems checked: 0 []
LayerRate declarations: 8, local theorems checked: 0 []
tools.Scan declarations: 1, local theorems checked: 0 []
tools.Audit declarations: 1, local theorems checked: 1 [openingLive]
tools.ReadEmbedded declarations: 5, local theorems checked: 0 []
~~~

</details>

<details>
<summary>N15</summary>

[Open audit-N15.txt](measure/stage5/clean/audit-N15.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
Classes.N15.checked : Gomoku.GKPC.verifiedCheck (0, 13) Classes.N15.cert = true
Classes.N15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 13)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 13))))
        Classes.N15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 13)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 13))))
        Classes.N15.cert)
      Bool.true))
  Bool.true
Project theorems checked: 701 (699 in Gomoku). Computation dependencies: 1.
Single-class audit only.
'Classes.N15.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Classes.N15.checked._native.native_decide.ax_1]
'Classes.N15.bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Classes.N15.checked._native.native_decide.ax_1]
~~~

</details>

<details>
<summary>H9</summary>

[Open audit-H9.txt](measure/stage5/clean/audit-H9.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
Classes.H9.checked : Gomoku.GKPC.verifiedCheck (6, 7) Classes.H9.cert = true
Classes.H9.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 6)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 6)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H9.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 6)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 6)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H9.cert)
      Bool.true))
  Bool.true
Project theorems checked: 701 (699 in Gomoku). Computation dependencies: 1.
Single-class audit only.
'Classes.H9.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Classes.H9.checked._native.native_decide.ax_1]
'Classes.H9.bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Classes.H9.checked._native.native_decide.ax_1]
~~~

</details>

<details>
<summary>Readback of the 35 constants</summary>

[Open read-embedded.txt](measure/stage5/clean/read-embedded.txt)

~~~text
H9 10312305 bytes
I9 7449220 bytes
H10 4894267 bytes
I10 5857173 bytes
J10 5750738 bytes
H11 4245891 bytes
I11 4340176 bytes
J11 6301893 bytes
K11 3851462 bytes
H12 3971504 bytes
I12 4372806 bytes
J12 3961354 bytes
K12 4559794 bytes
L12 3892336 bytes
H13 4378498 bytes
I13 4069312 bytes
J13 4149683 bytes
K13 4040167 bytes
L13 3811495 bytes
M13 3762993 bytes
H14 3538937 bytes
I14 3999014 bytes
J14 3815322 bytes
K14 3884849 bytes
L14 3506973 bytes
M14 3485998 bytes
N14 3368936 bytes
H15 3519850 bytes
I15 3710178 bytes
J15 3542675 bytes
K15 3639288 bytes
L15 3556919 bytes
M15 3304126 bytes
N15 3035273 bytes
O15 3177213 bytes
~~~

</details>

<details>
<summary>Final theorem, native axiom types and complete dependency list</summary>

[Open upper-audit.txt](measure/stage5/clean/upper-audit.txt)

~~~text
Spec SHA-256 4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec OK. Source scan OK (86 Lean files, 35 class modules, 35 native calls).
Classes.H15.checked : Gomoku.GKPC.verifiedCheck (0, 7) Classes.H15.cert = true
Classes.H15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H15.cert)
      Bool.true))
  Bool.true
Classes.I15.checked : Gomoku.GKPC.verifiedCheck (0, 8) Classes.I15.cert = true
Classes.I15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I15.cert)
      Bool.true))
  Bool.true
Classes.J15.checked : Gomoku.GKPC.verifiedCheck (0, 9) Classes.J15.cert = true
Classes.J15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J15.cert)
      Bool.true))
  Bool.true
Classes.K15.checked : Gomoku.GKPC.verifiedCheck (0, 10) Classes.K15.cert = true
Classes.K15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K15.cert)
      Bool.true))
  Bool.true
Classes.L15.checked : Gomoku.GKPC.verifiedCheck (0, 11) Classes.L15.cert = true
Classes.L15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L15.cert)
      Bool.true))
  Bool.true
Classes.M15.checked : Gomoku.GKPC.verifiedCheck (0, 12) Classes.M15.cert = true
Classes.M15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 12)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 12))))
        Classes.M15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 12)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 12))))
        Classes.M15.cert)
      Bool.true))
  Bool.true
Classes.N15.checked : Gomoku.GKPC.verifiedCheck (0, 13) Classes.N15.cert = true
Classes.N15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 13)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 13))))
        Classes.N15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 13)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 13))))
        Classes.N15.cert)
      Bool.true))
  Bool.true
Classes.O15.checked : Gomoku.GKPC.verifiedCheck (0, 14) Classes.O15.cert = true
Classes.O15.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 14)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 14))))
        Classes.O15.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 0)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 14)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 14))))
        Classes.O15.cert)
      Bool.true))
  Bool.true
Classes.H14.checked : Gomoku.GKPC.verifiedCheck (1, 7) Classes.H14.cert = true
Classes.H14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H14.cert)
      Bool.true))
  Bool.true
Classes.I14.checked : Gomoku.GKPC.verifiedCheck (1, 8) Classes.I14.cert = true
Classes.I14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I14.cert)
      Bool.true))
  Bool.true
Classes.J14.checked : Gomoku.GKPC.verifiedCheck (1, 9) Classes.J14.cert = true
Classes.J14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J14.cert)
      Bool.true))
  Bool.true
Classes.K14.checked : Gomoku.GKPC.verifiedCheck (1, 10) Classes.K14.cert = true
Classes.K14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K14.cert)
      Bool.true))
  Bool.true
Classes.L14.checked : Gomoku.GKPC.verifiedCheck (1, 11) Classes.L14.cert = true
Classes.L14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L14.cert)
      Bool.true))
  Bool.true
Classes.M14.checked : Gomoku.GKPC.verifiedCheck (1, 12) Classes.M14.cert = true
Classes.M14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 12)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 12))))
        Classes.M14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 12)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 12))))
        Classes.M14.cert)
      Bool.true))
  Bool.true
Classes.N14.checked : Gomoku.GKPC.verifiedCheck (1, 13) Classes.N14.cert = true
Classes.N14.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 13)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 13))))
        Classes.N14.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 1)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 13)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 13))))
        Classes.N14.cert)
      Bool.true))
  Bool.true
Classes.H13.checked : Gomoku.GKPC.verifiedCheck (2, 7) Classes.H13.cert = true
Classes.H13.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H13.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H13.cert)
      Bool.true))
  Bool.true
Classes.I13.checked : Gomoku.GKPC.verifiedCheck (2, 8) Classes.I13.cert = true
Classes.I13.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I13.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I13.cert)
      Bool.true))
  Bool.true
Classes.J13.checked : Gomoku.GKPC.verifiedCheck (2, 9) Classes.J13.cert = true
Classes.J13.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J13.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J13.cert)
      Bool.true))
  Bool.true
Classes.K13.checked : Gomoku.GKPC.verifiedCheck (2, 10) Classes.K13.cert = true
Classes.K13.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K13.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K13.cert)
      Bool.true))
  Bool.true
Classes.L13.checked : Gomoku.GKPC.verifiedCheck (2, 11) Classes.L13.cert = true
Classes.L13.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L13.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L13.cert)
      Bool.true))
  Bool.true
Classes.M13.checked : Gomoku.GKPC.verifiedCheck (2, 12) Classes.M13.cert = true
Classes.M13.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 12)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 12))))
        Classes.M13.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 2)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 12)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 12))))
        Classes.M13.cert)
      Bool.true))
  Bool.true
Classes.H12.checked : Gomoku.GKPC.verifiedCheck (3, 7) Classes.H12.cert = true
Classes.H12.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H12.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H12.cert)
      Bool.true))
  Bool.true
Classes.I12.checked : Gomoku.GKPC.verifiedCheck (3, 8) Classes.I12.cert = true
Classes.I12.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I12.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I12.cert)
      Bool.true))
  Bool.true
Classes.J12.checked : Gomoku.GKPC.verifiedCheck (3, 9) Classes.J12.cert = true
Classes.J12.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J12.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J12.cert)
      Bool.true))
  Bool.true
Classes.K12.checked : Gomoku.GKPC.verifiedCheck (3, 10) Classes.K12.cert = true
Classes.K12.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K12.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K12.cert)
      Bool.true))
  Bool.true
Classes.L12.checked : Gomoku.GKPC.verifiedCheck (3, 11) Classes.L12.cert = true
Classes.L12.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L12.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 3)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 3)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 11)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 11))))
        Classes.L12.cert)
      Bool.true))
  Bool.true
Classes.H11.checked : Gomoku.GKPC.verifiedCheck (4, 7) Classes.H11.cert = true
Classes.H11.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H11.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H11.cert)
      Bool.true))
  Bool.true
Classes.I11.checked : Gomoku.GKPC.verifiedCheck (4, 8) Classes.I11.cert = true
Classes.I11.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I11.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I11.cert)
      Bool.true))
  Bool.true
Classes.J11.checked : Gomoku.GKPC.verifiedCheck (4, 9) Classes.J11.cert = true
Classes.J11.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J11.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J11.cert)
      Bool.true))
  Bool.true
Classes.K11.checked : Gomoku.GKPC.verifiedCheck (4, 10) Classes.K11.cert = true
Classes.K11.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K11.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 4)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 4)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 10)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 10))))
        Classes.K11.cert)
      Bool.true))
  Bool.true
Classes.H10.checked : Gomoku.GKPC.verifiedCheck (5, 7) Classes.H10.cert = true
Classes.H10.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 5)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 5)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H10.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 5)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 5)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H10.cert)
      Bool.true))
  Bool.true
Classes.I10.checked : Gomoku.GKPC.verifiedCheck (5, 8) Classes.I10.cert = true
Classes.I10.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 5)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 5)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I10.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 5)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 5)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I10.cert)
      Bool.true))
  Bool.true
Classes.J10.checked : Gomoku.GKPC.verifiedCheck (5, 9) Classes.J10.cert = true
Classes.J10.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 5)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 5)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J10.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 5)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 5)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 9)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 9))))
        Classes.J10.cert)
      Bool.true))
  Bool.true
Classes.H9.checked : Gomoku.GKPC.verifiedCheck (6, 7) Classes.H9.cert = true
Classes.H9.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 6)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 6)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H9.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 6)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 6)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 7)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 7))))
        Classes.H9.cert)
      Bool.true))
  Bool.true
Classes.I9.checked : Gomoku.GKPC.verifiedCheck (6, 8) Classes.I9.cert = true
Classes.I9.checked._native.native_decide.ax_1 : @Eq.{1} Bool
  (@Decidable.decide
    (@Eq.{1} Bool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 6)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 6)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I9.cert)
      Bool.true)
    (instDecidableEqBool
      (Gomoku.GKPC.checkClass
        (@Prod.mk.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 6)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 6)))
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))) (nat_lit 8)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))) (nat_lit 8))))
        Classes.I9.cert)
      Bool.true))
  Bool.true
Project theorems checked: 786 (699 in Gomoku). Computation dependencies: 35.
upper33 OK. All 35 distinct literals agree with Gomoku.reps.
'upper33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Classes.H10.checked._native.native_decide.ax_1,
 Classes.H11.checked._native.native_decide.ax_1,
 Classes.H12.checked._native.native_decide.ax_1,
 Classes.H13.checked._native.native_decide.ax_1,
 Classes.H14.checked._native.native_decide.ax_1,
 Classes.H15.checked._native.native_decide.ax_1,
 Classes.H9.checked._native.native_decide.ax_1,
 Classes.I10.checked._native.native_decide.ax_1,
 Classes.I11.checked._native.native_decide.ax_1,
 Classes.I12.checked._native.native_decide.ax_1,
 Classes.I13.checked._native.native_decide.ax_1,
 Classes.I14.checked._native.native_decide.ax_1,
 Classes.I15.checked._native.native_decide.ax_1,
 Classes.I9.checked._native.native_decide.ax_1,
 Classes.J10.checked._native.native_decide.ax_1,
 Classes.J11.checked._native.native_decide.ax_1,
 Classes.J12.checked._native.native_decide.ax_1,
 Classes.J13.checked._native.native_decide.ax_1,
 Classes.J14.checked._native.native_decide.ax_1,
 Classes.J15.checked._native.native_decide.ax_1,
 Classes.K11.checked._native.native_decide.ax_1,
 Classes.K12.checked._native.native_decide.ax_1,
 Classes.K13.checked._native.native_decide.ax_1,
 Classes.K14.checked._native.native_decide.ax_1,
 Classes.K15.checked._native.native_decide.ax_1,
 Classes.L12.checked._native.native_decide.ax_1,
 Classes.L13.checked._native.native_decide.ax_1,
 Classes.L14.checked._native.native_decide.ax_1,
 Classes.L15.checked._native.native_decide.ax_1,
 Classes.M13.checked._native.native_decide.ax_1,
 Classes.M14.checked._native.native_decide.ax_1,
 Classes.M15.checked._native.native_decide.ax_1,
 Classes.N14.checked._native.native_decide.ax_1,
 Classes.N15.checked._native.native_decide.ax_1,
 Classes.O15.checked._native.native_decide.ax_1]
~~~

</details>
