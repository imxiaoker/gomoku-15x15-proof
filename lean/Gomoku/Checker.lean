import Gomoku.Traverse
import Gomoku.Parse

namespace Gomoku.GKPC

def runCheck (C : Certificate) (fuel cacheSize : Nat) : Bool :=
  rootTest C &&
  match dfs C fuel [⟨C.root, pack C.board, 225⟩]
      (Array.replicate C.nodes.size none) (newCache cacheSize) with
  | none => false
  | some z => z.all Option.isSome

theorem runCheck_sound {C : Certificate} {fuel cacheSize : Nat} (syntaxOK : C.WF)
    (pass : runCheck C fuel cacheSize = true) : ∃ Z, Accepted C Z := by
  unfold runCheck at pass
  obtain ⟨root,full⟩ := Bool.and_eq_true_iff.mp pass
  split at full
  · contradiction
  · rename_i z traversed
    obtain ⟨size,visit⟩ := dfs_sound Array.size_replicate (init_ok cacheSize)
      (.push (pack_ok C.board) .nil) traversed
    rw [replicate_ok] at visit
    exact ⟨interpret z, syntaxOK, (rootTest_ok _).mp root, visit,
      fun i hi => all_ok full i (by rwa [size])⟩

-- 每个显式引用至少两字节。另留根任务及最终空栈两步，耗尽步数只会拒绝。
def check (b : ByteArray) (cacheSize := 524288) : Bool :=
  match parse b with
  | none => false
  | some c => runCheck c (b.size + 2) cacheSize

theorem check_sound {b : ByteArray} {n : Nat} (pass : check b n = true) :
    ∃ C Z, parse b = some C ∧ Accepted C Z := by
  unfold check at pass
  split at pass
  · contradiction
  · rename_i c decoded
    obtain ⟨Z,h⟩ := runCheck_sound (parse_wf decoded) pass
    exact ⟨c,Z,decoded,h⟩

def checkClass (w : Cell) (b : ByteArray) : Bool :=
  match parse b with
  | none => false
  | some c => classTest c w && runCheck c (b.size + 2) 524288

theorem checkClass_sound {w : Cell} {b : ByteArray} (pass : checkClass w b = true) :
    ∃ C Z, parse b = some C ∧ Accepted C Z ∧ MatchesClass C w := by
  unfold checkClass at pass
  split at pass
  · contradiction
  · rename_i c decoded
    obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨Z,h⟩ := runCheck_sound (parse_wf decoded) hr
    exact ⟨c,Z,decoded,h,classTest_ok hc⟩

-- 保留 Lean 对 Bool 等式的标准判定器，供计算公理逐项进行语法匹配。
def verifiedCheck (w : Cell) (b : ByteArray) : Bool := decide (checkClass w b = true)

theorem verifiedCheck_sound {w : Cell} {b : ByteArray} (pass : verifiedCheck w b = true) :
    ∃ C Z, parse b = some C ∧ Accepted C Z ∧ MatchesClass C w :=
  checkClass_sound (of_decide_eq_true pass)

theorem verifiedClass_bound {w : Cell} {b : ByteArray} (pass : verifiedCheck w b = true) :
    ∃ d, d ≤ 31 ∧ BW (classRoot w) d := by
  obtain ⟨_,_,_,ok,root⟩ := verifiedCheck_sound pass
  exact class_bound ok root

end Gomoku.GKPC
