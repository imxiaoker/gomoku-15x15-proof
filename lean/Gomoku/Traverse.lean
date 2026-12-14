import Gomoku.Schedule

namespace Gomoku.GKPC

-- 待处理栈以表头为栈顶。先检查本次引用预算，重访只比完整键，首次访问检查并展开。
def dfs (C : Certificate) : Nat → List Work → Table → Cache → Option Table
  | 0, _, _, _ => none
  | _+1, [], d, _ => some d
  | fuel+1, t::ts, d, m =>
    match C.nodes[t.ref.id]? with
    | none => none
    | some u =>
      if (u.bound : Int) ≤ t.budget then
        let x := t.pos.localize t.ref.sym
        match slotAt d t.ref.id with
        | some k => if k = x.key then dfs C fuel ts d m else none
        | none =>
          let a := checkNode x C.cap u m
          if a.1 then
            dfs C fuel (expand x u ts) (d.setIfInBounds t.ref.id (some x.key)) a.2
          else none
      else none

theorem dfs_sound {C : Certificate} {fuel : Nat} {d z : Table} {m : Cache}
    {ts : List Work} {rs : List Request}
    (size : d.size = C.nodes.size) (valid : Valid m) (stack : Stack ts rs)
    (ok : dfs C fuel ts d m = some z) :
    z.size = C.nodes.size ∧ Visit C (interpret d) rs (interpret z) := by
  induction fuel generalizing ts rs d m with
  | zero => simp [dfs] at ok
  | succ fuel ih =>
    cases stack with
    | nil =>
      rw [dfs] at ok
      cases ok
      exact ⟨size,.done _⟩
    | @push t r a β x X model tail =>
      rw [dfs] at ok
      let q : Request := ⟨a,X,β⟩
      let y := x.localize a.sym
      have hy : Models y q.localBoard := model.localize a.sym
      dsimp only at ok
      split at ok
      · contradiction
      rename_i u node
      split at ok
      · rename_i budget
        split at ok
        · rename_i k old
          split at ok
          · rename_i eq
            obtain ⟨n,v⟩ := ih size valid tail ok
            have same : interpret d a.id = some q.localBoard := by
              rw [interpret,old,eq]
              exact congrArg some hy.board
            exact ⟨n,.revisit node same budget v⟩
          · contradiction
        · rename_i vacant
          split at ok
          · rename_i passed
            obtain ⟨nv,solvedNode⟩ := checkNode_ok (cap:=C.cap) (u:=u) hy m valid
            have checked := solvedNode.mp passed
            have legal : a.id < d.size := by
              rw [size]
              exact (Array.getElem?_eq_some_iff.mp node).choose
            have newSlot : interpret d a.id = none := by rw [interpret,vacant]; rfl
            obtain ⟨n,v⟩ := ih (by rw [Array.size_setIfInBounds,size]) nv
              (expand_ok hy tail checked) ok
            rw [write_ok (q:=q) legal hy.board] at v
            exact ⟨n,.fresh node newSlot budget checked v⟩
          · contradiction
      · contradiction

end Gomoku.GKPC
