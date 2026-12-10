import PeriodicAcoustic.Class65MiddleRotatedNumeratorData

/-! Exact same-copy and opposite-copy sums of the archive off-diagonal
Gaussian integer masses, before dividing by the common denominator. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class63

private def archiveMassPair (i a b : ℕ) : ℤ × ℤ :=
  match i,a,b with
  | 0,2,1 => (188292000,411684000)
  | 0,2,2 => (296478000,669006000)
  | 0,2,3 => (21060000,77220000)
  | 0,3,1 => (753168000,1228656000)
  | 0,3,2 => (4697784000,4682808000)
  | 0,3,3 => (84240000,308880000)
  | 0,4,1 => (3640135200,2780637600)
  | 0,4,2 => (296712000,26012460000)
  | 0,4,3 => (126360000,463320000)
  | 0,5,1 => (221832000,996840000)
  | 0,5,2 => (4287816000,4138056000)
  | 0,5,3 => (418704000,559728000)
  | 0,6,1 => (89856000,421200000)
  | 0,6,2 => (91494000,396630000)
  | 0,6,3 => (21060000,77220000)
  | 1,2,1 => (167232000,0)
  | 1,2,2 => (296712000,168168000)
  | 1,2,3 => (68796000,252252000)
  | 1,3,1 => (334464000,83616000)
  | 1,3,2 => (593424000,1339728000)
  | 1,3,3 => (137592000,504504000)
  | 1,4,1 => (3444979200,1638873600)
  | 1,4,2 => (547560000,5439408000)
  | 1,4,3 => (236028000,586716000)
  | 1,5,2 => (501696000,2006784000)
  | 1,5,3 => (334464000,752544000)
  | 1,6,2 => (250848000,501696000)
  | 1,6,3 => (167232000,334464000)
  | 2,2,1 => (167232000,334464000)
  | 2,2,2 => (250848000,501696000)
  | 2,3,1 => (334464000,752544000)
  | 2,3,2 => (501696000,2006784000)
  | 2,4,1 => (236028000,586716000)
  | 2,4,2 => (547560000,5439408000)
  | 2,4,3 => (3444979200,1638873600)
  | 2,5,1 => (137592000,504504000)
  | 2,5,2 => (593424000,1339728000)
  | 2,5,3 => (334464000,83616000)
  | 2,6,1 => (68796000,252252000)
  | 2,6,2 => (296712000,168168000)
  | 2,6,3 => (167232000,0)
  | 3,2,1 => (21060000,77220000)
  | 3,2,2 => (91494000,396630000)
  | 3,2,3 => (89856000,421200000)
  | 3,3,1 => (418704000,559728000)
  | 3,3,2 => (4287816000,4138056000)
  | 3,3,3 => (221832000,996840000)
  | 3,4,1 => (126360000,463320000)
  | 3,4,2 => (296712000,26012460000)
  | 3,4,3 => (3640135200,2780637600)
  | 3,5,1 => (84240000,308880000)
  | 3,5,2 => (4697784000,4682808000)
  | 3,5,3 => (753168000,1228656000)
  | 3,6,1 => (21060000,77220000)
  | 3,6,2 => (296478000,669006000)
  | 3,6,3 => (188292000,411684000)
  | 4,2,1 => (450372000,411684000)
  | 4,2,2 => (864318000,669006000)
  | 4,2,3 => (283140000,77220000)
  | 4,3,1 => (1801488000,1228656000)
  | 4,3,2 => (2061384000,4682808000)
  | 4,3,3 => (1132560000,308880000)
  | 4,4,1 => (6405079200,2688909600)
  | 4,4,2 => (1091688000,25951308000)
  | 4,4,3 => (1698840000,463320000)
  | 4,5,1 => (3655080000,813384000)
  | 4,5,2 => (3241368000,4015752000)
  | 4,5,3 => (1467024000,559728000)
  | 4,6,1 => (1544400000,329472000)
  | 4,6,2 => (1454310000,335478000)
  | 4,6,3 => (283140000,77220000)
  | 5,2,1 => (167232000,0)
  | 5,2,2 => (1091688000,229320000)
  | 5,2,3 => (1261260000,343980000)
  | 5,3,1 => (334464000,83616000)
  | 5,3,2 => (2183376000,1462032000)
  | 5,3,3 => (2522520000,687960000)
  | 5,4,1 => (3444979200,1638873600)
  | 5,4,2 => (1342536000,5500560000)
  | 5,4,3 => (1428492000,678444000)
  | 5,5,2 => (501696000,2006784000)
  | 5,5,3 => (334464000,752544000)
  | 5,6,2 => (250848000,501696000)
  | 5,6,3 => (167232000,334464000)
  | 6,2,1 => (167232000,334464000)
  | 6,2,2 => (250848000,501696000)
  | 6,3,1 => (334464000,752544000)
  | 6,3,2 => (501696000,2006784000)
  | 6,4,1 => (1428492000,678444000)
  | 6,4,2 => (1342536000,5500560000)
  | 6,4,3 => (3444979200,1638873600)
  | 6,5,1 => (2522520000,687960000)
  | 6,5,2 => (2183376000,1462032000)
  | 6,5,3 => (334464000,83616000)
  | 6,6,1 => (1261260000,343980000)
  | 6,6,2 => (1091688000,229320000)
  | 6,6,3 => (167232000,0)
  | 7,2,1 => (283140000,77220000)
  | 7,2,2 => (1454310000,335478000)
  | 7,2,3 => (1544400000,329472000)
  | 7,3,1 => (1467024000,559728000)
  | 7,3,2 => (3241368000,4015752000)
  | 7,3,3 => (3655080000,813384000)
  | 7,4,1 => (1698840000,463320000)
  | 7,4,2 => (1091688000,25951308000)
  | 7,4,3 => (6405079200,2688909600)
  | 7,5,1 => (1132560000,308880000)
  | 7,5,2 => (2061384000,4682808000)
  | 7,5,3 => (1801488000,1228656000)
  | 7,6,1 => (283140000,77220000)
  | 7,6,2 => (864318000,669006000)
  | 7,6,3 => (450372000,411684000)
  | _,_,_ => (0,0)

def archiveMassByCopy (i : LiftRow) (a : Fin 9) (b : Fin 5) (same : Bool) : ℤ :=
  let t := archiveMassPair (middleLiftLabelNumber i) a.val b.val
  if same then t.1 else t.2

def archivedTermMass (i j : LiftRow) (a : Fin 9) (b : Fin 5) (same : Bool) : ℤ :=
  if (i.1 == j.1) = same ∧ ¬ (i = j ∧ a = 4 ∧ b = 2) then
    let t := archivedRotatedNumerator i j a b
    |t.1|+|t.2|
  else 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow0 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (false,0) j a b same) =
        archiveMassByCopy (false,0) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow1 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (false,1) j a b same) =
        archiveMassByCopy (false,1) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow2 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (false,2) j a b same) =
        archiveMassByCopy (false,2) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow3 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (false,3) j a b same) =
        archiveMassByCopy (false,3) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow4 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (true,0) j a b same) =
        archiveMassByCopy (true,0) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow5 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (true,1) j a b same) =
        archiveMassByCopy (true,1) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow6 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (true,2) j a b same) =
        archiveMassByCopy (true,2) a b same := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem archiveMassByCopyRow7 :
    ∀ (a : Fin 9) (b : Fin 5) (same : Bool),
      (∑ j : LiftRow, archivedTermMass (true,3) j a b same) =
        archiveMassByCopy (true,3) a b same := by
  decide +kernel

theorem archiveMassByCopy_exact (i : LiftRow) (a : Fin 9) (b : Fin 5) (same : Bool) :
    (∑ j : LiftRow, archivedTermMass i j a b same) = archiveMassByCopy i a b same := by
  rcases i with ⟨s,k⟩
  cases s <;> fin_cases k
  · exact archiveMassByCopyRow0 a b same
  · exact archiveMassByCopyRow1 a b same
  · exact archiveMassByCopyRow2 a b same
  · exact archiveMassByCopyRow3 a b same
  · exact archiveMassByCopyRow4 a b same
  · exact archiveMassByCopyRow5 a b same
  · exact archiveMassByCopyRow6 a b same
  · exact archiveMassByCopyRow7 a b same

end PeriodicAcoustic.Class65
