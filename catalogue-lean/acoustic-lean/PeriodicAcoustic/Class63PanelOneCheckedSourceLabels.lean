import PeriodicAcoustic.Class63CheckedSourceOrder

/-! Check the source order using a shared proof of disk membership for
each of the 78 transverse coordinates. -/

namespace PeriodicAcoustic.Class63

private def panelOneCoord0 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,-5],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord1 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord2 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,-5],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord3 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord4 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-4,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord5 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-4,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord6 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![4,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord7 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![4,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord8 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord9 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord10 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,-5],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord11 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord12 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,-5],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord13 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord14 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord15 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord16 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,-5],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord17 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord18 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-4,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord19 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-4,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord20 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![4,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord21 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![4,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord22 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-4,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord23 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-4,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord24 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord25 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord26 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord27 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord28 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![4,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord29 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![4,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord30 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord31 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord32 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord33 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord34 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord35 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord36 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord37 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord38 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,-4],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord39 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord40 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord41 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord42 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord43 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord44 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord45 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord46 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord47 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord48 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord49 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-3,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord50 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord51 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![3,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord52 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord53 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord54 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord55 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord56 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord57 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord58 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,-3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord59 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord60 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord61 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord62 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord63 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-2,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord64 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord65 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![2,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord66 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord67 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord68 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord69 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord70 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,-2],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord71 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord72 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord73 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![-1,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord74 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord75 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![1,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord76 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,-1],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

private def panelOneCoord77 : ↥(transverseDisk (windowRow 0)) :=
  ⟨![0,0],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2200000 in
def panelOneTypedSourceLabels : List (FiniteLiftIndex (windowRow 0)) := [
  ((false,0),panelOneCoord0),
  ((false,0),panelOneCoord1),
  ((false,0),panelOneCoord2),
  ((false,0),panelOneCoord3),
  ((false,1),panelOneCoord0),
  ((false,1),panelOneCoord1),
  ((false,1),panelOneCoord2),
  ((false,1),panelOneCoord3),
  ((false,2),panelOneCoord0),
  ((false,2),panelOneCoord1),
  ((false,2),panelOneCoord2),
  ((false,2),panelOneCoord3),
  ((false,3),panelOneCoord0),
  ((false,3),panelOneCoord1),
  ((false,3),panelOneCoord2),
  ((false,3),panelOneCoord3),
  ((true,0),panelOneCoord0),
  ((true,0),panelOneCoord1),
  ((true,0),panelOneCoord2),
  ((true,0),panelOneCoord3),
  ((true,1),panelOneCoord0),
  ((true,1),panelOneCoord1),
  ((true,1),panelOneCoord2),
  ((true,1),panelOneCoord3),
  ((true,2),panelOneCoord0),
  ((true,2),panelOneCoord1),
  ((true,2),panelOneCoord2),
  ((true,2),panelOneCoord3),
  ((true,3),panelOneCoord0),
  ((true,3),panelOneCoord1),
  ((true,3),panelOneCoord2),
  ((true,3),panelOneCoord3),
  ((false,0),panelOneCoord4),
  ((false,0),panelOneCoord5),
  ((false,0),panelOneCoord6),
  ((false,0),panelOneCoord7),
  ((false,1),panelOneCoord4),
  ((false,1),panelOneCoord5),
  ((false,1),panelOneCoord6),
  ((false,1),panelOneCoord7),
  ((false,2),panelOneCoord4),
  ((false,2),panelOneCoord5),
  ((false,2),panelOneCoord6),
  ((false,2),panelOneCoord7),
  ((false,3),panelOneCoord4),
  ((false,3),panelOneCoord5),
  ((false,3),panelOneCoord6),
  ((false,3),panelOneCoord7),
  ((true,0),panelOneCoord4),
  ((true,0),panelOneCoord5),
  ((true,0),panelOneCoord6),
  ((true,0),panelOneCoord7),
  ((true,1),panelOneCoord4),
  ((true,1),panelOneCoord5),
  ((true,1),panelOneCoord6),
  ((true,1),panelOneCoord7),
  ((true,2),panelOneCoord4),
  ((true,2),panelOneCoord5),
  ((true,2),panelOneCoord6),
  ((true,2),panelOneCoord7),
  ((true,3),panelOneCoord4),
  ((true,3),panelOneCoord5),
  ((true,3),panelOneCoord6),
  ((true,3),panelOneCoord7),
  ((false,0),panelOneCoord8),
  ((false,0),panelOneCoord9),
  ((false,0),panelOneCoord10),
  ((false,0),panelOneCoord11),
  ((false,0),panelOneCoord12),
  ((false,0),panelOneCoord13),
  ((false,0),panelOneCoord14),
  ((false,0),panelOneCoord15),
  ((false,1),panelOneCoord8),
  ((false,1),panelOneCoord9),
  ((false,1),panelOneCoord10),
  ((false,1),panelOneCoord11),
  ((false,1),panelOneCoord12),
  ((false,1),panelOneCoord13),
  ((false,1),panelOneCoord14),
  ((false,1),panelOneCoord15),
  ((false,2),panelOneCoord8),
  ((false,2),panelOneCoord9),
  ((false,2),panelOneCoord10),
  ((false,2),panelOneCoord11),
  ((false,2),panelOneCoord12),
  ((false,2),panelOneCoord13),
  ((false,2),panelOneCoord14),
  ((false,2),panelOneCoord15),
  ((false,3),panelOneCoord8),
  ((false,3),panelOneCoord9),
  ((false,3),panelOneCoord10),
  ((false,3),panelOneCoord11),
  ((false,3),panelOneCoord12),
  ((false,3),panelOneCoord13),
  ((false,3),panelOneCoord14),
  ((false,3),panelOneCoord15),
  ((true,0),panelOneCoord8),
  ((true,0),panelOneCoord9),
  ((true,0),panelOneCoord10),
  ((true,0),panelOneCoord11),
  ((true,0),panelOneCoord12),
  ((true,0),panelOneCoord13),
  ((true,0),panelOneCoord14),
  ((true,0),panelOneCoord15),
  ((true,1),panelOneCoord8),
  ((true,1),panelOneCoord9),
  ((true,1),panelOneCoord10),
  ((true,1),panelOneCoord11),
  ((true,1),panelOneCoord12),
  ((true,1),panelOneCoord13),
  ((true,1),panelOneCoord14),
  ((true,1),panelOneCoord15),
  ((true,2),panelOneCoord8),
  ((true,2),panelOneCoord9),
  ((true,2),panelOneCoord10),
  ((true,2),panelOneCoord11),
  ((true,2),panelOneCoord12),
  ((true,2),panelOneCoord13),
  ((true,2),panelOneCoord14),
  ((true,2),panelOneCoord15),
  ((true,3),panelOneCoord8),
  ((true,3),panelOneCoord9),
  ((true,3),panelOneCoord10),
  ((true,3),panelOneCoord11),
  ((true,3),panelOneCoord12),
  ((true,3),panelOneCoord13),
  ((true,3),panelOneCoord14),
  ((true,3),panelOneCoord15),
  ((false,0),panelOneCoord16),
  ((false,0),panelOneCoord17),
  ((false,1),panelOneCoord16),
  ((false,1),panelOneCoord17),
  ((false,2),panelOneCoord16),
  ((false,2),panelOneCoord17),
  ((false,3),panelOneCoord16),
  ((false,3),panelOneCoord17),
  ((true,0),panelOneCoord16),
  ((true,0),panelOneCoord17),
  ((true,1),panelOneCoord16),
  ((true,1),panelOneCoord17),
  ((true,2),panelOneCoord16),
  ((true,2),panelOneCoord17),
  ((true,3),panelOneCoord16),
  ((true,3),panelOneCoord17),
  ((false,0),panelOneCoord18),
  ((false,0),panelOneCoord19),
  ((false,0),panelOneCoord20),
  ((false,0),panelOneCoord21),
  ((false,1),panelOneCoord18),
  ((false,1),panelOneCoord19),
  ((false,1),panelOneCoord20),
  ((false,1),panelOneCoord21),
  ((false,2),panelOneCoord18),
  ((false,2),panelOneCoord19),
  ((false,2),panelOneCoord20),
  ((false,2),panelOneCoord21),
  ((false,3),panelOneCoord18),
  ((false,3),panelOneCoord19),
  ((false,3),panelOneCoord20),
  ((false,3),panelOneCoord21),
  ((true,0),panelOneCoord18),
  ((true,0),panelOneCoord19),
  ((true,0),panelOneCoord20),
  ((true,0),panelOneCoord21),
  ((true,1),panelOneCoord18),
  ((true,1),panelOneCoord19),
  ((true,1),panelOneCoord20),
  ((true,1),panelOneCoord21),
  ((true,2),panelOneCoord18),
  ((true,2),panelOneCoord19),
  ((true,2),panelOneCoord20),
  ((true,2),panelOneCoord21),
  ((true,3),panelOneCoord18),
  ((true,3),panelOneCoord19),
  ((true,3),panelOneCoord20),
  ((true,3),panelOneCoord21),
  ((false,0),panelOneCoord22),
  ((false,0),panelOneCoord23),
  ((false,0),panelOneCoord24),
  ((false,0),panelOneCoord25),
  ((false,0),panelOneCoord26),
  ((false,0),panelOneCoord27),
  ((false,0),panelOneCoord28),
  ((false,0),panelOneCoord29),
  ((false,1),panelOneCoord22),
  ((false,1),panelOneCoord23),
  ((false,1),panelOneCoord24),
  ((false,1),panelOneCoord25),
  ((false,1),panelOneCoord26),
  ((false,1),panelOneCoord27),
  ((false,1),panelOneCoord28),
  ((false,1),panelOneCoord29),
  ((false,2),panelOneCoord22),
  ((false,2),panelOneCoord23),
  ((false,2),panelOneCoord24),
  ((false,2),panelOneCoord25),
  ((false,2),panelOneCoord26),
  ((false,2),panelOneCoord27),
  ((false,2),panelOneCoord28),
  ((false,2),panelOneCoord29),
  ((false,3),panelOneCoord22),
  ((false,3),panelOneCoord23),
  ((false,3),panelOneCoord24),
  ((false,3),panelOneCoord25),
  ((false,3),panelOneCoord26),
  ((false,3),panelOneCoord27),
  ((false,3),panelOneCoord28),
  ((false,3),panelOneCoord29),
  ((true,0),panelOneCoord22),
  ((true,0),panelOneCoord23),
  ((true,0),panelOneCoord24),
  ((true,0),panelOneCoord25),
  ((true,0),panelOneCoord26),
  ((true,0),panelOneCoord27),
  ((true,0),panelOneCoord28),
  ((true,0),panelOneCoord29),
  ((true,1),panelOneCoord22),
  ((true,1),panelOneCoord23),
  ((true,1),panelOneCoord24),
  ((true,1),panelOneCoord25),
  ((true,1),panelOneCoord26),
  ((true,1),panelOneCoord27),
  ((true,1),panelOneCoord28),
  ((true,1),panelOneCoord29),
  ((true,2),panelOneCoord22),
  ((true,2),panelOneCoord23),
  ((true,2),panelOneCoord24),
  ((true,2),panelOneCoord25),
  ((true,2),panelOneCoord26),
  ((true,2),panelOneCoord27),
  ((true,2),panelOneCoord28),
  ((true,2),panelOneCoord29),
  ((true,3),panelOneCoord22),
  ((true,3),panelOneCoord23),
  ((true,3),panelOneCoord24),
  ((true,3),panelOneCoord25),
  ((true,3),panelOneCoord26),
  ((true,3),panelOneCoord27),
  ((true,3),panelOneCoord28),
  ((true,3),panelOneCoord29),
  ((false,0),panelOneCoord30),
  ((false,0),panelOneCoord31),
  ((false,0),panelOneCoord32),
  ((false,0),panelOneCoord33),
  ((false,1),panelOneCoord30),
  ((false,1),panelOneCoord31),
  ((false,1),panelOneCoord32),
  ((false,1),panelOneCoord33),
  ((false,2),panelOneCoord30),
  ((false,2),panelOneCoord31),
  ((false,2),panelOneCoord32),
  ((false,2),panelOneCoord33),
  ((false,3),panelOneCoord30),
  ((false,3),panelOneCoord31),
  ((false,3),panelOneCoord32),
  ((false,3),panelOneCoord33),
  ((true,0),panelOneCoord30),
  ((true,0),panelOneCoord31),
  ((true,0),panelOneCoord32),
  ((true,0),panelOneCoord33),
  ((true,1),panelOneCoord30),
  ((true,1),panelOneCoord31),
  ((true,1),panelOneCoord32),
  ((true,1),panelOneCoord33),
  ((true,2),panelOneCoord30),
  ((true,2),panelOneCoord31),
  ((true,2),panelOneCoord32),
  ((true,2),panelOneCoord33),
  ((true,3),panelOneCoord30),
  ((true,3),panelOneCoord31),
  ((true,3),panelOneCoord32),
  ((true,3),panelOneCoord33),
  ((false,0),panelOneCoord34),
  ((false,0),panelOneCoord35),
  ((false,0),panelOneCoord36),
  ((false,0),panelOneCoord37),
  ((false,1),panelOneCoord34),
  ((false,1),panelOneCoord35),
  ((false,1),panelOneCoord36),
  ((false,1),panelOneCoord37),
  ((false,2),panelOneCoord34),
  ((false,2),panelOneCoord35),
  ((false,2),panelOneCoord36),
  ((false,2),panelOneCoord37),
  ((false,3),panelOneCoord34),
  ((false,3),panelOneCoord35),
  ((false,3),panelOneCoord36),
  ((false,3),panelOneCoord37),
  ((true,0),panelOneCoord34),
  ((true,0),panelOneCoord35),
  ((true,0),panelOneCoord36),
  ((true,0),panelOneCoord37),
  ((true,1),panelOneCoord34),
  ((true,1),panelOneCoord35),
  ((true,1),panelOneCoord36),
  ((true,1),panelOneCoord37),
  ((true,2),panelOneCoord34),
  ((true,2),panelOneCoord35),
  ((true,2),panelOneCoord36),
  ((true,2),panelOneCoord37),
  ((true,3),panelOneCoord34),
  ((true,3),panelOneCoord35),
  ((true,3),panelOneCoord36),
  ((true,3),panelOneCoord37),
  ((false,0),panelOneCoord38),
  ((false,0),panelOneCoord39),
  ((false,1),panelOneCoord38),
  ((false,1),panelOneCoord39),
  ((false,2),panelOneCoord38),
  ((false,2),panelOneCoord39),
  ((false,3),panelOneCoord38),
  ((false,3),panelOneCoord39),
  ((true,0),panelOneCoord38),
  ((true,0),panelOneCoord39),
  ((true,1),panelOneCoord38),
  ((true,1),panelOneCoord39),
  ((true,2),panelOneCoord38),
  ((true,2),panelOneCoord39),
  ((true,3),panelOneCoord38),
  ((true,3),panelOneCoord39),
  ((false,0),panelOneCoord40),
  ((false,0),panelOneCoord41),
  ((false,0),panelOneCoord42),
  ((false,0),panelOneCoord43),
  ((false,1),panelOneCoord40),
  ((false,1),panelOneCoord41),
  ((false,1),panelOneCoord42),
  ((false,1),panelOneCoord43),
  ((false,2),panelOneCoord40),
  ((false,2),panelOneCoord41),
  ((false,2),panelOneCoord42),
  ((false,2),panelOneCoord43),
  ((false,3),panelOneCoord40),
  ((false,3),panelOneCoord41),
  ((false,3),panelOneCoord42),
  ((false,3),panelOneCoord43),
  ((true,0),panelOneCoord40),
  ((true,0),panelOneCoord41),
  ((true,0),panelOneCoord42),
  ((true,0),panelOneCoord43),
  ((true,1),panelOneCoord40),
  ((true,1),panelOneCoord41),
  ((true,1),panelOneCoord42),
  ((true,1),panelOneCoord43),
  ((true,2),panelOneCoord40),
  ((true,2),panelOneCoord41),
  ((true,2),panelOneCoord42),
  ((true,2),panelOneCoord43),
  ((true,3),panelOneCoord40),
  ((true,3),panelOneCoord41),
  ((true,3),panelOneCoord42),
  ((true,3),panelOneCoord43),
  ((false,0),panelOneCoord44),
  ((false,0),panelOneCoord45),
  ((false,0),panelOneCoord46),
  ((false,0),panelOneCoord47),
  ((false,1),panelOneCoord44),
  ((false,1),panelOneCoord45),
  ((false,1),panelOneCoord46),
  ((false,1),panelOneCoord47),
  ((false,2),panelOneCoord44),
  ((false,2),panelOneCoord45),
  ((false,2),panelOneCoord46),
  ((false,2),panelOneCoord47),
  ((false,3),panelOneCoord44),
  ((false,3),panelOneCoord45),
  ((false,3),panelOneCoord46),
  ((false,3),panelOneCoord47),
  ((true,0),panelOneCoord44),
  ((true,0),panelOneCoord45),
  ((true,0),panelOneCoord46),
  ((true,0),panelOneCoord47),
  ((true,1),panelOneCoord44),
  ((true,1),panelOneCoord45),
  ((true,1),panelOneCoord46),
  ((true,1),panelOneCoord47),
  ((true,2),panelOneCoord44),
  ((true,2),panelOneCoord45),
  ((true,2),panelOneCoord46),
  ((true,2),panelOneCoord47),
  ((true,3),panelOneCoord44),
  ((true,3),panelOneCoord45),
  ((true,3),panelOneCoord46),
  ((true,3),panelOneCoord47),
  ((false,0),panelOneCoord48),
  ((false,0),panelOneCoord49),
  ((false,0),panelOneCoord50),
  ((false,0),panelOneCoord51),
  ((false,1),panelOneCoord48),
  ((false,1),panelOneCoord49),
  ((false,1),panelOneCoord50),
  ((false,1),panelOneCoord51),
  ((false,2),panelOneCoord48),
  ((false,2),panelOneCoord49),
  ((false,2),panelOneCoord50),
  ((false,2),panelOneCoord51),
  ((false,3),panelOneCoord48),
  ((false,3),panelOneCoord49),
  ((false,3),panelOneCoord50),
  ((false,3),panelOneCoord51),
  ((true,0),panelOneCoord48),
  ((true,0),panelOneCoord49),
  ((true,0),panelOneCoord50),
  ((true,0),panelOneCoord51),
  ((true,1),panelOneCoord48),
  ((true,1),panelOneCoord49),
  ((true,1),panelOneCoord50),
  ((true,1),panelOneCoord51),
  ((true,2),panelOneCoord48),
  ((true,2),panelOneCoord49),
  ((true,2),panelOneCoord50),
  ((true,2),panelOneCoord51),
  ((true,3),panelOneCoord48),
  ((true,3),panelOneCoord49),
  ((true,3),panelOneCoord50),
  ((true,3),panelOneCoord51),
  ((false,0),panelOneCoord52),
  ((false,0),panelOneCoord53),
  ((false,0),panelOneCoord54),
  ((false,0),panelOneCoord55),
  ((false,1),panelOneCoord52),
  ((false,1),panelOneCoord53),
  ((false,1),panelOneCoord54),
  ((false,1),panelOneCoord55),
  ((false,2),panelOneCoord52),
  ((false,2),panelOneCoord53),
  ((false,2),panelOneCoord54),
  ((false,2),panelOneCoord55),
  ((false,3),panelOneCoord52),
  ((false,3),panelOneCoord53),
  ((false,3),panelOneCoord54),
  ((false,3),panelOneCoord55),
  ((true,0),panelOneCoord52),
  ((true,0),panelOneCoord53),
  ((true,0),panelOneCoord54),
  ((true,0),panelOneCoord55),
  ((true,1),panelOneCoord52),
  ((true,1),panelOneCoord53),
  ((true,1),panelOneCoord54),
  ((true,1),panelOneCoord55),
  ((true,2),panelOneCoord52),
  ((true,2),panelOneCoord53),
  ((true,2),panelOneCoord54),
  ((true,2),panelOneCoord55),
  ((true,3),panelOneCoord52),
  ((true,3),panelOneCoord53),
  ((true,3),panelOneCoord54),
  ((true,3),panelOneCoord55),
  ((false,0),panelOneCoord56),
  ((false,0),panelOneCoord57),
  ((false,0),panelOneCoord58),
  ((false,0),panelOneCoord59),
  ((false,0),panelOneCoord60),
  ((false,0),panelOneCoord61),
  ((false,1),panelOneCoord56),
  ((false,1),panelOneCoord57),
  ((false,1),panelOneCoord58),
  ((false,1),panelOneCoord59),
  ((false,1),panelOneCoord60),
  ((false,1),panelOneCoord61),
  ((false,2),panelOneCoord56),
  ((false,2),panelOneCoord57),
  ((false,2),panelOneCoord58),
  ((false,2),panelOneCoord59),
  ((false,2),panelOneCoord60),
  ((false,2),panelOneCoord61),
  ((false,3),panelOneCoord56),
  ((false,3),panelOneCoord57),
  ((false,3),panelOneCoord58),
  ((false,3),panelOneCoord59),
  ((false,3),panelOneCoord60),
  ((false,3),panelOneCoord61),
  ((true,0),panelOneCoord56),
  ((true,0),panelOneCoord57),
  ((true,0),panelOneCoord58),
  ((true,0),panelOneCoord59),
  ((true,0),panelOneCoord60),
  ((true,0),panelOneCoord61),
  ((true,1),panelOneCoord56),
  ((true,1),panelOneCoord57),
  ((true,1),panelOneCoord58),
  ((true,1),panelOneCoord59),
  ((true,1),panelOneCoord60),
  ((true,1),panelOneCoord61),
  ((true,2),panelOneCoord56),
  ((true,2),panelOneCoord57),
  ((true,2),panelOneCoord58),
  ((true,2),panelOneCoord59),
  ((true,2),panelOneCoord60),
  ((true,2),panelOneCoord61),
  ((true,3),panelOneCoord56),
  ((true,3),panelOneCoord57),
  ((true,3),panelOneCoord58),
  ((true,3),panelOneCoord59),
  ((true,3),panelOneCoord60),
  ((true,3),panelOneCoord61),
  ((false,0),panelOneCoord62),
  ((false,0),panelOneCoord63),
  ((false,0),panelOneCoord64),
  ((false,0),panelOneCoord65),
  ((false,1),panelOneCoord62),
  ((false,1),panelOneCoord63),
  ((false,1),panelOneCoord64),
  ((false,1),panelOneCoord65),
  ((false,2),panelOneCoord62),
  ((false,2),panelOneCoord63),
  ((false,2),panelOneCoord64),
  ((false,2),panelOneCoord65),
  ((false,3),panelOneCoord62),
  ((false,3),panelOneCoord63),
  ((false,3),panelOneCoord64),
  ((false,3),panelOneCoord65),
  ((true,0),panelOneCoord62),
  ((true,0),panelOneCoord63),
  ((true,0),panelOneCoord64),
  ((true,0),panelOneCoord65),
  ((true,1),panelOneCoord62),
  ((true,1),panelOneCoord63),
  ((true,1),panelOneCoord64),
  ((true,1),panelOneCoord65),
  ((true,2),panelOneCoord62),
  ((true,2),panelOneCoord63),
  ((true,2),panelOneCoord64),
  ((true,2),panelOneCoord65),
  ((true,3),panelOneCoord62),
  ((true,3),panelOneCoord63),
  ((true,3),panelOneCoord64),
  ((true,3),panelOneCoord65),
  ((false,0),panelOneCoord66),
  ((false,0),panelOneCoord67),
  ((false,0),panelOneCoord68),
  ((false,0),panelOneCoord69),
  ((false,1),panelOneCoord66),
  ((false,1),panelOneCoord67),
  ((false,1),panelOneCoord68),
  ((false,1),panelOneCoord69),
  ((false,2),panelOneCoord66),
  ((false,2),panelOneCoord67),
  ((false,2),panelOneCoord68),
  ((false,2),panelOneCoord69),
  ((false,3),panelOneCoord66),
  ((false,3),panelOneCoord67),
  ((false,3),panelOneCoord68),
  ((false,3),panelOneCoord69),
  ((true,0),panelOneCoord66),
  ((true,0),panelOneCoord67),
  ((true,0),panelOneCoord68),
  ((true,0),panelOneCoord69),
  ((true,1),panelOneCoord66),
  ((true,1),panelOneCoord67),
  ((true,1),panelOneCoord68),
  ((true,1),panelOneCoord69),
  ((true,2),panelOneCoord66),
  ((true,2),panelOneCoord67),
  ((true,2),panelOneCoord68),
  ((true,2),panelOneCoord69),
  ((true,3),panelOneCoord66),
  ((true,3),panelOneCoord67),
  ((true,3),panelOneCoord68),
  ((true,3),panelOneCoord69),
  ((false,0),panelOneCoord70),
  ((false,0),panelOneCoord71),
  ((false,1),panelOneCoord70),
  ((false,1),panelOneCoord71),
  ((false,2),panelOneCoord70),
  ((false,2),panelOneCoord71),
  ((false,3),panelOneCoord70),
  ((false,3),panelOneCoord71),
  ((true,0),panelOneCoord70),
  ((true,0),panelOneCoord71),
  ((true,1),panelOneCoord70),
  ((true,1),panelOneCoord71),
  ((true,2),panelOneCoord70),
  ((true,2),panelOneCoord71),
  ((true,3),panelOneCoord70),
  ((true,3),panelOneCoord71),
  ((false,0),panelOneCoord72),
  ((false,0),panelOneCoord73),
  ((false,0),panelOneCoord74),
  ((false,0),panelOneCoord75),
  ((false,1),panelOneCoord72),
  ((false,1),panelOneCoord73),
  ((false,1),panelOneCoord74),
  ((false,1),panelOneCoord75),
  ((false,2),panelOneCoord72),
  ((false,2),panelOneCoord73),
  ((false,2),panelOneCoord74),
  ((false,2),panelOneCoord75),
  ((false,3),panelOneCoord72),
  ((false,3),panelOneCoord73),
  ((false,3),panelOneCoord74),
  ((false,3),panelOneCoord75),
  ((true,0),panelOneCoord72),
  ((true,0),panelOneCoord73),
  ((true,0),panelOneCoord74),
  ((true,0),panelOneCoord75),
  ((true,1),panelOneCoord72),
  ((true,1),panelOneCoord73),
  ((true,1),panelOneCoord74),
  ((true,1),panelOneCoord75),
  ((true,2),panelOneCoord72),
  ((true,2),panelOneCoord73),
  ((true,2),panelOneCoord74),
  ((true,2),panelOneCoord75),
  ((true,3),panelOneCoord72),
  ((true,3),panelOneCoord73),
  ((true,3),panelOneCoord74),
  ((true,3),panelOneCoord75),
  ((false,0),panelOneCoord76),
  ((false,0),panelOneCoord77),
  ((false,1),panelOneCoord76),
  ((false,1),panelOneCoord77),
  ((false,2),panelOneCoord76),
  ((false,2),panelOneCoord77),
  ((false,3),panelOneCoord76),
  ((false,3),panelOneCoord77),
  ((true,0),panelOneCoord76),
  ((true,0),panelOneCoord77),
  ((true,1),panelOneCoord76),
  ((true,1),panelOneCoord77),
  ((true,2),panelOneCoord76),
  ((true,2),panelOneCoord77),
  ((true,3),panelOneCoord76),
  ((true,3),panelOneCoord77)]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
theorem panelOneTypedSourceLabels_check :
    checkLiftSourceLabels 0 panelOneTypedSourceLabels = true := by
  decide +kernel

theorem panelOneTypedSourceLabels_eq :
    panelOneTypedSourceLabels = liftSourceLabels (windowRow 0) :=
  eq_liftSourceLabels_of_check 0 panelOneTypedSourceLabels_check

theorem panelOneTypedPresetLookup (a : Fin (windowRow 0).liftSize) :
    panelOneTypedSourceLabels[(presetPivotOrdinal 0 a).val]? = some (presetLiftLabel 0 a) :=
  checkedSourceLabels_presetLookup 0 panelOneTypedSourceLabels_check a


end PeriodicAcoustic.Class63
