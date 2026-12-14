import Gomoku
import Classes

open Gomoku

-- 只在内核中核对整张代表元表。顺序与 cells 的行优先枚举一致。
private theorem representatives : reps = [
    (0, 7), (0, 8), (0, 9), (0, 10), (0, 11),
    (0, 12), (0, 13), (0, 14), (1, 7), (1, 8),
    (1, 9), (1, 10), (1, 11), (1, 12), (1, 13),
    (2, 7), (2, 8), (2, 9), (2, 10), (2, 11),
    (2, 12), (3, 7), (3, 8), (3, 9), (3, 10),
    (3, 11), (4, 7), (4, 8), (4, 9), (4, 10),
    (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)] := by
  decide +kernel

-- 每一项都由这一格上的 verifiedClass_bound 给出。
theorem upper33 : Gomoku.Upper33 := by
  apply upper33_of_classes
  rw [representatives]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨Classes.H15.bound, Classes.I15.bound, Classes.J15.bound,
    Classes.K15.bound, Classes.L15.bound, Classes.M15.bound,
    Classes.N15.bound, Classes.O15.bound, Classes.H14.bound,
    Classes.I14.bound, Classes.J14.bound, Classes.K14.bound,
    Classes.L14.bound, Classes.M14.bound, Classes.N14.bound,
    Classes.H13.bound, Classes.I13.bound, Classes.J13.bound,
    Classes.K13.bound, Classes.L13.bound, Classes.M13.bound,
    Classes.H12.bound, Classes.I12.bound, Classes.J12.bound,
    Classes.K12.bound, Classes.L12.bound, Classes.H11.bound,
    Classes.I11.bound, Classes.J11.bound, Classes.K11.bound,
    Classes.H10.bound, Classes.I10.bound, Classes.J10.bound,
    Classes.H9.bound, Classes.I9.bound⟩
