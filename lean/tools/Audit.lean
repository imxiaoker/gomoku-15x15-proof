import Gomoku
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- 单独运行本文件也先验证审定稿。校验过程不作为任何定理的前提。
run_cmd do
  let cmd := if System.Platform.isWindows then "python" else "python3"
  let r ← IO.Process.output { cmd, args := #["tools/check_spec.py"] }
  unless r.exitCode == 0 do throwError m!"{r.stderr}"
  Lean.logInfo r.stdout.trimAscii.toString

open Gomoku Gomoku.Color

-- 检查目标的字面陈述，不给出该命题的证明。
example : Upper33 ↔ BW empty 33 := Iff.rfl
#check @Gomoku.IMM
#check @Gomoku.VCF_sound

theorem openingLive : Live empty.board := by
  have h (c : Color) : ¬ Five empty.board c := by
    rintro ⟨w, hw⟩
    have h0 := hw 0
    simp [empty] at h0
  exact ⟨h black, h white⟩

-- 棋盘已满时，两边都没有可用的制胜策略。只在 Live 时解释为和棋。
example (X : Board) (s : Color) (d : Nat) (full : ∀ p, X p ≠ none) : ¬ BW ⟨X, s⟩ d := by
  cases d with
  | zero => simp [BW]
  | succ d =>
    cases s <;> rw [BW]
    · rintro ⟨m, free, _⟩; exact full m free
    · rintro ⟨⟨w, free⟩, _⟩; exact full w free

example (X : Board) : ¬ BW ⟨X, white⟩ 1 := by
  rw [BW]
  rintro ⟨⟨w, hw⟩, h⟩
  have impossible := (h w hw).2
  rw [BW] at impossible
  exact impossible

-- 规则边界检查。空盘不能一手成五。
example : ¬ BW empty 1 := by
  change ¬ BW ⟨empty.board, black⟩ 1
  rw [BW]
  rintro ⟨p, hp, win | ⟨_, tail⟩⟩
  · obtain ⟨_, w, _, rest⟩ := (five_iff_fp openingLive.1 hp).mp win
    have same (i : Fin 5) : w.cell i = p := by
      by_cases hi : w.cell i = p
      · exact hi
      · have h := rest i hi
        simp [empty] at h
    have e : (0 : Fin 5) = 1 := cell_injective w ((same 0).trans (same 1).symm)
    contradiction
  · rw [BW] at tail
    exact tail

-- 数学层若出现白名单以外的传递依赖，审计直接报错。
run_cmd do
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  for decl in [``openingLive, ``Gomoku.Upper33, ``Gomoku.window_count, ``Gomoku.windows_nodup,
      ``Gomoku.mem_windows, ``Gomoku.cell_injective, ``Gomoku.window_endpoints,
      ``Gomoku.BW.mono, ``Gomoku.five_iff_fp, ``Gomoku.fp_enemy, ``Gomoku.FP.keep,
      ``Gomoku.fp_outside_four, ``Gomoku.IMM, ``Gomoku.VCF.mono, ``Gomoku.VCF_sound,
      ``Gomoku.put_comm, ``Gomoku.Live.afterWhite, ``Gomoku.Live.afterBlack,
      ``Gomoku.IMM_double, ``Gomoku.IMM_single, ``Gomoku.NullLine.unique,
      ``Gomoku.NULL,
      ``Gomoku.BWz.pos, ``Gomoku.BWz.mono, ``Gomoku.BWz.whiteTurn,
      ``Gomoku.BWz.blackTurn, ``Gomoku.vcfDepth.bound, ``Gomoku.Basic.sound,
      ``Gomoku.DEF,
      ``Gomoku.cells_nodup, ``Gomoku.Sym.inj, ``Gomoku.Sym.onto,
      ``Gomoku.Sym.preserves_count, ``Gomoku.Sym.windows, ``Gomoku.Sym.five,
      ``Gomoku.Sym.live, ``Gomoku.Sym.fp, ``Gomoku.Sym.f4,
      ``Gomoku.Sym.bw,
      ``Gomoku.five_iff_run, ``Gomoku.same_future, ``Gomoku.bw_iff_strategy,
      ``Gomoku.BW.succ, ``Gomoku.black_even,
      ``Gomoku.Virtual.simulate, ``Gomoku.pass_iff,
      ``Gomoku.Certificate.WF, ``Gomoku.Checked, ``Gomoku.Visit,
      ``Gomoku.Accepted, ``Gomoku.low_budget,
      ``Gomoku.stones_list, ``Gomoku.Certificate.RootOK.counts, ``Gomoku.stones_put,
      ``Gomoku.Counts.afterBlack, ``Gomoku.Counts.afterWhite, ``Gomoku.Counts.unique,
      ``Gomoku.Counts.symm, ``Gomoku.Checked.child, ``Gomoku.Visit.stable,
      ``Gomoku.Visit.links, ``Gomoku.Accepted.registered, ``Gomoku.Accepted.start,
      ``Gomoku.WhiteOK.sound, ``Gomoku.Checked.sound, ``Gomoku.jobs_decrease,
      ``Gomoku.Accepted.turnAt, ``Gomoku.Accepted.each, ``Gomoku.Accepted.root,
      ``Gomoku.certificate_sound,
      ``Gomoku.rep_count, ``Gomoku.reply_count, ``Gomoku.reps_nodup,
      ``Gomoku.orbit_test, ``Gomoku.orbit_cover, ``Gomoku.unique_rep,
      ``Gomoku.Sym.fixed, ``Gomoku.class_symmetry, ``Gomoku.class_reduction,
      ``Gomoku.class_bound, ``Gomoku.upper33_of_classes, ``Gomoku.upper33_of_accepted,
      ``Gomoku.GKPC.decodeCell_id, ``Gomoku.GKPC.parse_wf,
      ``Gomoku.GKPC.on_minus, ``Gomoku.GKPC.on_drop, ``Gomoku.GKPC.mem_indices,
      ``Gomoku.GKPC.on_gather, ``Gomoku.GKPC.has_iff, ``Gomoku.GKPC.mem_points,
      ``Gomoku.GKPC.marks_ext,
      ``Gomoku.GKPC.need_put, ``Gomoku.GKPC.need_one, ``Gomoku.GKPC.need_two,
      ``Gomoku.GKPC.through_ok, ``Gomoku.GKPC.spread_ok, ``Gomoku.GKPC.initial_layers,
      ``Gomoku.GKPC.ExactLayers.add, ``Gomoku.GKPC.ExactLayers.block, ``Gomoku.GKPC.ExactLayers.fp,
      ``Gomoku.GKPC.ExactLayers.fourPoints,
      ``Gomoku.GKPC.start_ok, ``Gomoku.GKPC.Models.add, ``Gomoku.GKPC.Models.board,
      ``Gomoku.GKPC.Models.fp, ``Gomoku.GKPC.Models.four, ``Gomoku.GKPC.Models.turn,
      ``Gomoku.GKPC.pack_ok, ``Gomoku.GKPC.Models.localize,
      ``Gomoku.GKPC.init_ok, ``Gomoku.GKPC.lookup_ok, ``Gomoku.GKPC.probe_ok,
      ``Gomoku.GKPC.Limits.learn_ok, ``Gomoku.GKPC.remember_ok,
      ``Gomoku.GKPC.trySome_ok, ``Gomoku.GKPC.requireAll_ok, ``Gomoku.GKPC.cached_ok,
      ``Gomoku.GKPC.classify_ok, ``Gomoku.GKPC.moves_ok, ``Gomoku.GKPC.tryMove_ok,
      ``Gomoku.GKPC.search_ok,
      ``Gomoku.GKPC.step_ok, ``Gomoku.GKPC.region_ok, ``Gomoku.GKPC.evalLine_sound,
      ``Gomoku.GKPC.evalLine_complete, ``Gomoku.GKPC.checkLine_sound, ``Gomoku.GKPC.checkLine_complete,
      ``Gomoku.GKPC.afterImm_ok, ``Gomoku.GKPC.pending_ok, ``Gomoku.GKPC.resolve_ok,
      ``Gomoku.GKPC.replay_ok, ``Gomoku.GKPC.checkWhite_ok,
      ``Gomoku.GKPC.isFive_ok, ``Gomoku.GKPC.rootTest_ok, ``Gomoku.GKPC.classTest_ok,
      ``Gomoku.GKPC.checkNode_ok,
      ``Gomoku.GKPC.schedule_ok, ``Gomoku.GKPC.expand_ok, ``Gomoku.GKPC.write_ok,
      ``Gomoku.GKPC.all_ok, ``Gomoku.GKPC.dfs_sound,
      ``Gomoku.GKPC.runCheck_sound, ``Gomoku.GKPC.check_sound, ``Gomoku.GKPC.checkClass_sound,
      ``Gomoku.GKPC.verifiedCheck_sound, ``Gomoku.GKPC.verifiedClass_bound] do
    for dependency in ← Lean.collectAxioms decl do
      unless allowed.contains dependency do
        throwError m!"unexpected dependency {dependency} in {decl}"

#print axioms openingLive
#print axioms Gomoku.Upper33
#print axioms Gomoku.window_count
#print axioms Gomoku.windows_nodup
#print axioms Gomoku.mem_windows
#print axioms Gomoku.cell_injective
#print axioms Gomoku.window_endpoints
#print axioms Gomoku.BW.mono
#print axioms Gomoku.five_iff_fp
#print axioms Gomoku.fp_enemy
#print axioms Gomoku.FP.keep
#print axioms Gomoku.fp_outside_four
#print axioms Gomoku.IMM
#print axioms Gomoku.VCF.mono
#print axioms Gomoku.VCF_sound
#print axioms Gomoku.put_comm
#print axioms Gomoku.Live.afterWhite
#print axioms Gomoku.Live.afterBlack
#print axioms Gomoku.IMM_double
#print axioms Gomoku.IMM_single
#print axioms Gomoku.NullLine.unique
#print axioms Gomoku.NULL
#print axioms Gomoku.BWz.pos
#print axioms Gomoku.BWz.mono
#print axioms Gomoku.BWz.whiteTurn
#print axioms Gomoku.BWz.blackTurn
#print axioms Gomoku.vcfDepth.bound
#print axioms Gomoku.Basic.sound
#print axioms Gomoku.DEF
#print axioms Gomoku.cells_nodup
#print axioms Gomoku.Sym.inj
#print axioms Gomoku.Sym.onto
#print axioms Gomoku.Sym.preserves_count
#print axioms Gomoku.Sym.windows
#print axioms Gomoku.Sym.five
#print axioms Gomoku.Sym.live
#print axioms Gomoku.Sym.fp
#print axioms Gomoku.Sym.f4
#print axioms Gomoku.Sym.bw
#print axioms Gomoku.five_iff_run
#print axioms Gomoku.same_future
#print axioms Gomoku.bw_iff_strategy
#print axioms Gomoku.BW.succ
#print axioms Gomoku.black_even
#print axioms Gomoku.Virtual.simulate
#print axioms Gomoku.pass_iff

-- 也检查未单独打印的辅助定理，包括私有证明以及自动生成的等式。
set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut total : Nat := 0
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Gomoku).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if let .axiomInfo _ := ci then throwError m!"unapproved declaration {n}"
    unless ci.isTheorem do continue
    for dep in ← Lean.collectAxioms n do
      unless allowed.contains dep do throwError m!"unexpected dependency {dep} in {n}"
    total := total + 1
  unless total > 0 do throwError "no project theorems found"
  Lean.logInfo m!"Gomoku modules: {total} theorem declarations checked. No extra dependencies."
#print axioms Gomoku.Certificate.WF
#print axioms Gomoku.Checked
#print axioms Gomoku.Visit
#print axioms Gomoku.Accepted
#print axioms Gomoku.low_budget
#print axioms Gomoku.stones_list
#print axioms Gomoku.Certificate.RootOK.counts
#print axioms Gomoku.stones_put
#print axioms Gomoku.Counts.afterBlack
#print axioms Gomoku.Counts.afterWhite
#print axioms Gomoku.Counts.unique
#print axioms Gomoku.Counts.symm
#print axioms Gomoku.Checked.child
#print axioms Gomoku.Visit.stable
#print axioms Gomoku.Visit.links
#print axioms Gomoku.Accepted.registered
#print axioms Gomoku.Accepted.start
#print axioms Gomoku.WhiteOK.sound
#print axioms Gomoku.Checked.sound
#print axioms Gomoku.jobs_decrease
#print axioms Gomoku.Accepted.turnAt
#print axioms Gomoku.Accepted.each
#print axioms Gomoku.Accepted.root
#print axioms Gomoku.certificate_sound
#print axioms Gomoku.rep_count
#print axioms Gomoku.reply_count
#print axioms Gomoku.reps_nodup
#print axioms Gomoku.orbit_test
#print axioms Gomoku.orbit_cover
#print axioms Gomoku.unique_rep
#print axioms Gomoku.Sym.fixed
#print axioms Gomoku.class_symmetry
#print axioms Gomoku.class_reduction
#print axioms Gomoku.class_bound
#print axioms Gomoku.upper33_of_classes
#print axioms Gomoku.upper33_of_accepted
#print axioms Gomoku.GKPC.decodeCell_id
#print axioms Gomoku.GKPC.parse_wf
#print axioms Gomoku.GKPC.on_minus
#print axioms Gomoku.GKPC.on_drop
#print axioms Gomoku.GKPC.mem_indices
#print axioms Gomoku.GKPC.on_gather
#print axioms Gomoku.GKPC.has_iff
#print axioms Gomoku.GKPC.mem_points
#print axioms Gomoku.GKPC.marks_ext
#print axioms Gomoku.GKPC.need_put
#print axioms Gomoku.GKPC.need_one
#print axioms Gomoku.GKPC.need_two
#print axioms Gomoku.GKPC.through_ok
#print axioms Gomoku.GKPC.spread_ok
#print axioms Gomoku.GKPC.initial_layers
#print axioms Gomoku.GKPC.ExactLayers.add
#print axioms Gomoku.GKPC.ExactLayers.block
#print axioms Gomoku.GKPC.ExactLayers.fp
#print axioms Gomoku.GKPC.ExactLayers.fourPoints
#print axioms Gomoku.GKPC.start_ok
#print axioms Gomoku.GKPC.Models.add
#print axioms Gomoku.GKPC.Models.board
#print axioms Gomoku.GKPC.Models.fp
#print axioms Gomoku.GKPC.Models.four
#print axioms Gomoku.GKPC.Models.turn
#print axioms Gomoku.GKPC.pack_ok
#print axioms Gomoku.GKPC.Models.localize
#print axioms Gomoku.GKPC.init_ok
#print axioms Gomoku.GKPC.lookup_ok
#print axioms Gomoku.GKPC.probe_ok
#print axioms Gomoku.GKPC.Limits.learn_ok
#print axioms Gomoku.GKPC.remember_ok
#print axioms Gomoku.GKPC.trySome_ok
#print axioms Gomoku.GKPC.requireAll_ok
#print axioms Gomoku.GKPC.cached_ok
#print axioms Gomoku.GKPC.classify_ok
#print axioms Gomoku.GKPC.moves_ok
#print axioms Gomoku.GKPC.tryMove_ok
#print axioms Gomoku.GKPC.search_ok
#print axioms Gomoku.GKPC.step_ok
#print axioms Gomoku.GKPC.region_ok
#print axioms Gomoku.GKPC.evalLine_sound
#print axioms Gomoku.GKPC.evalLine_complete
#print axioms Gomoku.GKPC.checkLine_sound
#print axioms Gomoku.GKPC.checkLine_complete
#print axioms Gomoku.GKPC.afterImm_ok
#print axioms Gomoku.GKPC.pending_ok
#print axioms Gomoku.GKPC.resolve_ok
#print axioms Gomoku.GKPC.replay_ok
#print axioms Gomoku.GKPC.checkWhite_ok
#print axioms Gomoku.GKPC.isFive_ok
#print axioms Gomoku.GKPC.rootTest_ok
#print axioms Gomoku.GKPC.classTest_ok
#print axioms Gomoku.GKPC.checkNode_ok
#print axioms Gomoku.GKPC.schedule_ok
#print axioms Gomoku.GKPC.expand_ok
#print axioms Gomoku.GKPC.write_ok
#print axioms Gomoku.GKPC.all_ok
#print axioms Gomoku.GKPC.dfs_sound
#print axioms Gomoku.GKPC.runCheck_sound
#print axioms Gomoku.GKPC.check_sound
#print axioms Gomoku.GKPC.checkClass_sound
#print axioms Gomoku.GKPC.verifiedCheck_sound
#print axioms Gomoku.GKPC.verifiedClass_bound
