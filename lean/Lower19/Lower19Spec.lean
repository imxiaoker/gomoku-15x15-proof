import Gomoku.Spec

/-! 15×15 自由五子棋。预算从空盘起，包含形成五连的半步。 -/
namespace Lower19

def Lower19 : Prop := ¬ Gomoku.BW Gomoku.empty 18

def Lower19All : Prop := ∀ d : Nat, d ≤ 18 → ¬ Gomoku.BW Gomoku.empty d

def Bounds19_33 : Prop := Lower19All ∧ Gomoku.BW Gomoku.empty 33

end Lower19
