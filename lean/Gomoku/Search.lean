import Gomoku.Decisions

namespace Gomoku.GKPC
open Color

def moves (x : Packed) : List Cell :=
  let fw := x.fp white
  points (if fw = 0 then x.four black else fw)

theorem moves_ok {x : Packed} {X : Board} (h : Models x X) (p : Cell) :
    p ∈ moves x ↔ Candidate X p := by
  unfold moves
  by_cases e : x.fp white = 0
  · have noW : ¬ HasFP X white := fun hit => (marked_exists (h.fp white)).mpr hit e
    have noP : ¬ FP X white p := fun hit => noW ⟨p,hit⟩
    simp [e, mem_points (h.four black), Candidate, noW, noP]
  · have hit : HasFP X white := (marked_exists (h.fp white)).mp e
    simp [e, mem_points (h.fp white), Candidate, hit]

-- 对一个候选点执行定义 7 第 4 条。单一挡点必须在更新后的棋形上递归。
def tryMove (sub : Packed → Test) (x : Packed) (p : Cell) : Test :=
  let y := x.add black p
  if y.fp white = 0 then
    match classify (y.fp black) with
    | .zero => answer false
    | .many => answer true
    | .one f => sub (y.add white f)
  else answer false

def force (Y : Board) (k : Nat) : Prop :=
  ¬ HasFP Y white ∧ ∃ f, FP Y black f ∧
    ((∃ g, FP Y black g ∧ g ≠ f) ∨
     ((∀ g, FP Y black g → g = f) ∧ VCF (put Y white f) k))

theorem force_unique {Y : Board} {k : Nat} {f : Cell} (safe : ¬ HasFP Y white)
    (one : SingleFP Y f) : force Y k ↔ VCF (put Y white f) k := by
  refine ⟨?_, fun h => ⟨safe, f, one.1, .inr ⟨one.2,h⟩⟩⟩
  rintro ⟨_, p, hp, many | ⟨_, win⟩⟩
  · exact (Single_not_double one ⟨p,hp,many⟩).elim
  · rwa [one.2 p hp] at win

variable {X : Board} {x : Packed} {k : Nat}

theorem tryMove_ok {sub : Packed → Test}
    (ih : ∀ {Y y}, Models y Y → Solves (sub y) (VCF Y k))
    (model : Models x X) {p : Cell} (cand : Candidate X p) :
    Solves (tryMove sub x p) (force (put X black p) k) := by
  have h := model.add cand.free black
  unfold tryMove
  dsimp only
  split
  · rename_i eq
    have safe : ¬ HasFP (put X black p) white :=
      fun hit => (marked_exists (h.fp white)).mpr hit eq
    have kind := classify_ok (h.fp black)
    cases e : classify ((x.add black p).fp black) with
    | zero =>
      rw [e, AsSize] at kind
      exact no fun ⟨_, f, fp, _⟩ => kind ⟨f,fp⟩
    | many =>
      rw [e, AsSize] at kind
      obtain ⟨a, ha, b, hb, ne⟩ := kind
      exact yes ⟨safe,a,ha,.inl ⟨b,hb,ne⟩⟩
    | one f =>
      rw [e, AsSize] at kind
      exact (ih (h.add kind.1.1 white)).congr (force_unique safe kind).symm
  · rename_i ne
    exact no (fun proof => proof.1 ((marked_exists (h.fp white)).mp ne))

-- 外层预算倒数；不使用结点限额或散列值作为判定依据。
def search : Nat → Packed → Test
  | 0, _ => answer false
  | 1, x => answer (x.fp black != 0)
  | k+2, x =>
    if x.fp black = 0 then
      cached x.key (k+2) (trySome (tryMove (search (k+1)) x) (moves x))
    else answer true

theorem search_ok (k : Nat) (model : Models x X) :
    Solves (search k x) (VCF X k) := by
  induction k generalizing X x with
  | zero => rw [search]; exact no (by simp [VCF])
  | succ k ih =>
    cases k with
    | zero =>
      rw [search]
      apply solved
      have iff : x.fp black ≠ 0 ↔ HasFP X black := marked_exists (model.fp black)
      simp [VCF, iff]
    | succ k =>
      rw [search]
      split
      · rename_i eq
        have noB : ¬ HasFP X black :=
          fun hit => (marked_exists (model.fp black)).mpr hit eq
        have body : Solves (trySome (tryMove (search (k+1)) x) (moves x)) (VCF X (k+2)) := by
          apply (trySome_ok (R := fun p => force (put X black p) (k+1))
            (fun p hp => tryMove_ok (fun {_ _} m => ih m) model ((moves_ok model p).mp hp))).congr
          rw [VCF]
          simp only [moves_ok model, force, noB, not_false_eq_true, false_or,
            Nat.succ_le_succ_iff, Nat.zero_le, true_and]
        simpa only [model.board] using
          (cached_ok (key := x.key) (k := k+2) (f := trySome (tryMove (search (k+1)) x) (moves x))
            (by rw [model.board]; exact body))
      · rename_i nz
        rw [VCF]
        exact yes (.inl ((marked_exists (model.fp black)).mp nz))

end Gomoku.GKPC
