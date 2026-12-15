import Lower19.Table3

/-! 表 3 的全部四列和对称扩展只用于诊断。每个白二仍须由求值器直接核验。 -/
namespace LB

private def columns : List (Pt × List (Pt × Pt)) := [
  (firstWhite, table3),
  ((1, 0), [
    ((-1, -1), (-2, -2)),
    (( 0, -1), ( 0, -2)),
    (( 1, -1), ( 0, -1)),
    ((-1,  0), (-2,  0)),
    ((-1,  1), (-2,  2)),
    (( 0,  1), ( 0,  2)),
    (( 1,  1), ( 0,  1))]),
  ((2, 1), [
    ((-1, -1), ( 0, -1)),
    (( 0, -1), (-1, -1)),
    (( 1, -1), ( 2, -2)),
    ((-1,  0), (-2,  0)),
    (( 1,  0), ( 1, -1)),
    ((-1,  1), (-1,  0)),
    (( 0,  1), ( 0,  2)),
    (( 1,  1), (-1, -1))]),
  ((2, 2), [
    ((-1, -1), ( 0, -1)),
    (( 0, -1), ( 0, -2)),
    (( 1, -1), ( 0, -1)),
    ((-1,  0), (-2,  0)),
    (( 1,  0), ( 0, -1)),
    ((-1,  1), ( 0,  1)),
    (( 0,  1), (-1,  0)),
    (( 1,  1), ( 0,  1))])]

private def symmetries : List (Pt → Pt) := [
  id, fun (x, y) => (-x, y), fun (x, y) => (x, -y), fun (x, y) => (-x, -y),
  fun (x, y) => (y, x), fun (x, y) => (-y, x), fun (x, y) => (y, -x),
  fun (x, y) => (-y, -x)]

/-- 所有三元组均依次为白一、黑二、白二。 -/
def diagTable : List (Pt × Pt × Pt) :=
  columns.flatMap fun (w, rows) => rows.map fun (b, y) => (w, b, y)

def diagWhites : PS :=
  let axis : List Int := [-2, -1, 0, 1, 2]
  axis.flatMap fun x => axis.filterMap fun y =>
    if (x, y) == O || (x == 0 && y.natAbs == 2) || (y == 0 && x.natAbs == 2) then
      none
    else some (x, y)

/-- 对每个白一先固定整列使用的变换。原四列优先取恒等变换。 -/
def diagOpen : List (Pt × Pt × Pt) :=
  diagWhites.flatMap fun w =>
    columns.flatMap fun (v, rows) =>
      match symmetries.find? (fun g => g v == w) with
      | none => []
      | some g => rows.map fun (b, y) => (w, g b, g y)

private def covers (whites : PS) (rows : List (Pt × Pt × Pt)) : Bool :=
  let expected := whites.flatMap fun w =>
    (neighbors.filter (· != w)).map fun b => (w, b)
  let pairs := rows.map fun (w, b, _) => (w, b)
  pairs.length == expected.length && expected.all pairs.contains &&
    rows.all fun (w, b, y) => y != O && y != w && y != b

def diagOpenOK : Bool :=
  diagTable.length == 30 && covers [(1, -1), (1, 0), (2, 1), (2, 2)] diagTable &&
  diagWhites.length == 20 && diagOpen.length == 152 && covers diagWhites diagOpen

end LB
