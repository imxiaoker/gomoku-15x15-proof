import Std

namespace LB

theorem keep_fold {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α)
    (keep : ∀ s a, P s → P (f s a)) {s : β} (hs : P s) : P (xs.foldl f s) :=
  List.foldlRecOn (motive := P) xs f hs (fun b h a _ => keep b a h)

theorem gain_fold {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α)
    (keep : ∀ s a, P s → P (f s a)) {x : α} (hx : x ∈ xs)
    (gain : ∀ s, P (f s x)) (s : β) : P (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact keep_fold P f as keep (gain s)
    · exact ih h (f s a)

end LB
