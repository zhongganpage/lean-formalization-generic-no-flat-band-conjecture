import PeriodicAcoustic.Class63InteriorPivotColumn208
import PeriodicAcoustic.Class63PanelOneCheckedSourceLabels
import PeriodicAcoustic.Class63PresetFirstPivot

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

private def firstPivotLabel : FiniteLiftIndex (windowRow 0) :=
  ((false,1),⟨![(-1 : ℤ),3],(mem_transverseDisk_iff 0 _).mpr (by norm_num [transverseEnergyQ,windowRow])⟩)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2200000 in
private def panelOneColumnInSourceOrder : List DyadicComplexRect := [
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨15426605224886306645202836086475160984213148740314811218893209,15426605224886306645202836086475160984213148740314811218893210⟩,⟨-30853210449772613290405672172950321968426297480629622437786420,-30853210449772613290405672172950321968426297480629622437786419⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨0,0⟩,⟨10284403483257537763468557390983440656142099160209874145928806,10284403483257537763468557390983440656142099160209874145928807⟩⟩,
  zeroRect,
  ⟨⟨0,0⟩,⟨10284403483257537763468557390983440656142099160209874145928806,10284403483257537763468557390983440656142099160209874145928807⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨201574308271847740163983724863275436860385143540113533260204605,201574308271847740163983724863275436860385143540113533260204606⟩,⟨-100787154135923870081991862431637718430192571770056766630102303,-100787154135923870081991862431637718430192571770056766630102302⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨0,0⟩,⟨-5142201741628768881734278695491720328071049580104937072964404,-5142201741628768881734278695491720328071049580104937072964403⟩⟩,
  zeroRect,
  ⟨⟨0,0⟩,⟨-20568806966515075526937114781966881312284198320419748291857613,-20568806966515075526937114781966881312284198320419748291857612⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨-30853210449772613290405672172950321968426297480629622437786420,-30853210449772613290405672172950321968426297480629622437786419⟩,⟨61706420899545226580811344345900643936852594961259244875572838,61706420899545226580811344345900643936852594961259244875572839⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨0,0⟩,⟨-61706420899545226580811344345900643936852594961259244875572839,-61706420899545226580811344345900643936852594961259244875572838⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨20568806966515075526937114781966881312284198320419748291857612,20568806966515075526937114781966881312284198320419748291857613⟩,⟨10284403483257537763468557390983440656142099160209874145928806,10284403483257537763468557390983440656142099160209874145928807⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨-12222322796334051409196774362045618839482308143756884012978825,-12222322796334051409196774362045618839482308143756884012978824⟩,⟨-24444645592668102818393548724091237678964616287513768025957649,-24444645592668102818393548724091237678964616287513768025957648⟩⟩,
  zeroRect,
  ⟨⟨-12222322796334051409196774362045618839482308143756884012978825,-12222322796334051409196774362045618839482308143756884012978824⟩,⟨-24444645592668102818393548724091237678964616287513768025957649,-24444645592668102818393548724091237678964616287513768025957648⟩⟩,
  zeroRect,
  ⟨⟨-284329219136194308025625307003782115125200206372175449662053378,-284329219136194308025625307003782115125200206372175449662053377⟩,⟨0,0⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨13546247871604144889941793876929681162754332102813752139973390,13546247871604144889941793876929681162754332102813752139973391⟩,⟨-3588028827181267839120560134540864557273456236864265793449043,-3588028827181267839120560134540864557273456236864265793449042⟩⟩,
  zeroRect,
  ⟨⟨-1880357353282161755261042209545479821458816637501059078919820,-1880357353282161755261042209545479821458816637501059078919819⟩,⟨27265181622591345451285112038409457411152841243765356644337376,27265181622591345451285112038409457411152841243765356644337377⟩⟩,
  zeroRect,
  ⟨⟨-2221937697629818453545319534353770127311249671250537182456167930,-2221937697629818453545319534353770127311249671250537182456167929⟩,⟨293316559792085783190566859768589286026948264668149899382115043,293316559792085783190566859768589286026948264668149899382115044⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨-15426605224886306645202836086475160984213148740314811218893210,-15426605224886306645202836086475160984213148740314811218893209⟩,⟨0,0⟩⟩,
  zeroRect,
  ⟨⟨-15426605224886306645202836086475160984213148740314811218893210,-15426605224886306645202836086475160984213148740314811218893209⟩,⟨0,0⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨24444645592668102818393548724091237678964616287513768025957648,24444645592668102818393548724091237678964616287513768025957649⟩,⟨48889291185336205636787097448182475357929232575027536051915296,48889291185336205636787097448182475357929232575027536051915297⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨3760714706564323510522084419090959642917633275002118157839638,3760714706564323510522084419090959642917633275002118157839639⟩,⟨-54530363245182690902570224076818914822305682487530713288674754,-54530363245182690902570224076818914822305682487530713288674753⟩⟩,
  zeroRect,
  ⟨⟨0,0⟩,⟨-61706420899545226580811344345900643936852594961259244875572839,-61706420899545226580811344345900643936852594961259244875572838⟩⟩,
  zeroRect,
  ⟨⟨30853210449772613290405672172950321968426297480629622437786419,30853210449772613290405672172950321968426297480629622437786420⟩,⟨0,0⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨-41137613933030151053874229563933762624568396640839496583715226,-41137613933030151053874229563933762624568396640839496583715225⟩,⟨-20568806966515075526937114781966881312284198320419748291857613,-20568806966515075526937114781966881312284198320419748291857612⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨0,0⟩,⟨-5142201741628768881734278695491720328071049580104937072964404,-5142201741628768881734278695491720328071049580104937072964403⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨36666968389002154227590323086136856518446924431270652038936472,36666968389002154227590323086136856518446924431270652038936473⟩,⟨-18333484194501077113795161543068428259223462215635326019468237,-18333484194501077113795161543068428259223462215635326019468236⟩⟩,
  zeroRect,
  ⟨⟨36666968389002154227590323086136856518446924431270652038936472,36666968389002154227590323086136856518446924431270652038936473⟩,⟨-18333484194501077113795161543068428259223462215635326019468237,-18333484194501077113795161543068428259223462215635326019468236⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨-20328965467371942649990553275647304804445063545228286674648453,-20328965467371942649990553275647304804445063545228286674648452⟩,⟨7463867453334295130576994076665220923953874203958285527549077,7463867453334295130576994076665220923953874203958285527549078⟩⟩,
  zeroRect,
  ⟨⟨-40897772433887018176927668057614186116729261865648034966506066,-40897772433887018176927668057614186116729261865648034966506065⟩,⟨-2820536029923242632891563314318219732188224956251588618379729,-2820536029923242632891563314318219732188224956251588618379728⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨-73333936778004308455180646172273713036893848862541304077872945,-73333936778004308455180646172273713036893848862541304077872944⟩,⟨36666968389002154227590323086136856518446924431270652038936472,36666968389002154227590323086136856518446924431270652038936473⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  ⟨⟨81795544867774036353855336115228372233458523731296069933012130,81795544867774036353855336115228372233458523731296069933012131⟩,⟨5641072059846485265783126628636439464376449912503177236759457,5641072059846485265783126628636439464376449912503177236759458⟩⟩,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect,
  zeroRect]

private def pairedInteriorColumn := panelOneTypedSourceLabels.zip panelOneColumnInSourceOrder

private def checkInteriorColumnBlock (b : ℕ) : Bool :=
  ((pairedInteriorColumn.drop (24*b)).take 24).all fun e =>
    decide (interiorFixedLiftColumn208 (windowRow 0) false firstPivotLabel e.1 = e.2)


set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock0_check : checkInteriorColumnBlock 0 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock1_check : checkInteriorColumnBlock 1 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock2_check : checkInteriorColumnBlock 2 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock3_check : checkInteriorColumnBlock 3 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock4_check : checkInteriorColumnBlock 4 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock5_check : checkInteriorColumnBlock 5 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock6_check : checkInteriorColumnBlock 6 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock7_check : checkInteriorColumnBlock 7 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock8_check : checkInteriorColumnBlock 8 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock9_check : checkInteriorColumnBlock 9 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock10_check : checkInteriorColumnBlock 10 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock11_check : checkInteriorColumnBlock 11 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock12_check : checkInteriorColumnBlock 12 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock13_check : checkInteriorColumnBlock 13 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock14_check : checkInteriorColumnBlock 14 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock15_check : checkInteriorColumnBlock 15 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock16_check : checkInteriorColumnBlock 16 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock17_check : checkInteriorColumnBlock 17 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock18_check : checkInteriorColumnBlock 18 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock19_check : checkInteriorColumnBlock 19 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock20_check : checkInteriorColumnBlock 20 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock21_check : checkInteriorColumnBlock 21 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock22_check : checkInteriorColumnBlock 22 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock23_check : checkInteriorColumnBlock 23 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock24_check : checkInteriorColumnBlock 24 = true := by
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem interiorColumnSourceBlock25_check : checkInteriorColumnBlock 25 = true := by
  decide +kernel

private theorem interiorColumnSourceBlocks_check (b : ℕ) (hb : b < 26) :
    checkInteriorColumnBlock b = true := by
  interval_cases b
  · exact interiorColumnSourceBlock0_check
  · exact interiorColumnSourceBlock1_check
  · exact interiorColumnSourceBlock2_check
  · exact interiorColumnSourceBlock3_check
  · exact interiorColumnSourceBlock4_check
  · exact interiorColumnSourceBlock5_check
  · exact interiorColumnSourceBlock6_check
  · exact interiorColumnSourceBlock7_check
  · exact interiorColumnSourceBlock8_check
  · exact interiorColumnSourceBlock9_check
  · exact interiorColumnSourceBlock10_check
  · exact interiorColumnSourceBlock11_check
  · exact interiorColumnSourceBlock12_check
  · exact interiorColumnSourceBlock13_check
  · exact interiorColumnSourceBlock14_check
  · exact interiorColumnSourceBlock15_check
  · exact interiorColumnSourceBlock16_check
  · exact interiorColumnSourceBlock17_check
  · exact interiorColumnSourceBlock18_check
  · exact interiorColumnSourceBlock19_check
  · exact interiorColumnSourceBlock20_check
  · exact interiorColumnSourceBlock21_check
  · exact interiorColumnSourceBlock22_check
  · exact interiorColumnSourceBlock23_check
  · exact interiorColumnSourceBlock24_check
  · exact interiorColumnSourceBlock25_check

private def panelOneInitialPivot : Fin (windowRow 0).liftSize := ⟨0,by decide⟩

private theorem panelOneInitialPivot_label : presetLiftLabel 0 panelOneInitialPivot = firstPivotLabel :=
  panelZeroPresetFirstLabel

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1800000 in
theorem panelOneInitialPivot_emptyExterior :
    prunedExteriorCoeffs liftCoefficientTable (windowRow 0) (presetLiftLabel 0 panelOneInitialPivot) = ∅ := by
  rw [panelOneInitialPivot_label,← Finset.card_eq_zero,prunedExteriorCoeffs_card_eq_source]
  decide +kernel

set_option maxRecDepth 6500 in
private theorem panelOneColumnInSourceOrder_size : panelOneColumnInSourceOrder.length = 624 := by
  rfl

def panelOneRecordedColumnAt (a : Fin (windowRow 0).liftSize) : DyadicComplexRect :=
  (panelOneColumnInSourceOrder[(presetPivotOrdinal 0 a).val]?).getD zeroRect

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4500000 in
private theorem panelOneInteriorEntry_eq (a : Fin (windowRow 0).liftSize) :
    interiorFixedLiftColumn208 (windowRow 0) false firstPivotLabel (presetLiftLabel 0 a) =
      panelOneRecordedColumnAt a := by
  let k := (presetPivotOrdinal 0 a).val
  let b := k/24
  let q := k%24
  have hk : k < 624 := (presetPivotOrdinal 0 a).isLt
  have hb : b < 26 := by
    dsimp only [b]
    omega
  have hq : q < 24 := Nat.mod_lt k (by decide)
  have hDecomp : 24*b+q = k := by
    dsimp only [b,q]
    omega
  have hz : panelOneColumnInSourceOrder[k]? = some (panelOneRecordedColumnAt a) := by
    have hin : k < panelOneColumnInSourceOrder.length := by simpa only [panelOneColumnInSourceOrder_size] using hk
    change panelOneColumnInSourceOrder[k]? = some ((panelOneColumnInSourceOrder[k]?).getD zeroRect)
    simp only [List.getElem?_eq_getElem hin,Option.getD_some]
  have hPair : pairedInteriorColumn[k]? = some (presetLiftLabel 0 a,panelOneRecordedColumnAt a) := by
    unfold pairedInteriorColumn
    apply List.getElem?_zip_eq_some.mpr
    exact ⟨panelOneTypedPresetLookup a,hz⟩
  have hMem : (presetLiftLabel 0 a,panelOneRecordedColumnAt a) ∈ (pairedInteriorColumn.drop (24*b)).take 24 := by
    apply List.mem_of_getElem? (i := q)
    rw [List.getElem?_take_of_lt hq,List.getElem?_drop,hDecomp]
    exact hPair
  have hChecked := interiorColumnSourceBlocks_check b hb
  unfold checkInteriorColumnBlock at hChecked
  exact of_decide_eq_true
    (List.all_eq_true.mp hChecked (presetLiftLabel 0 a,panelOneRecordedColumnAt a) hMem)

theorem panelOneInteriorPivotColumn_lookup (a : Fin (windowRow 0).liftSize) :
    lookup (presetInitial208 0 false) a.val 0 = panelOneRecordedColumnAt a := by
  calc
    _ = interiorFixedLiftColumn208 (windowRow 0) false (presetLiftLabel 0 panelOneInitialPivot)
        (presetLiftLabel 0 a) := presetInitial208_lookup_of_emptyExterior 0 false a panelOneInitialPivot
          (Nat.zero_le _) panelOneInitialPivot_emptyExterior
    _ = interiorFixedLiftColumn208 (windowRow 0) false firstPivotLabel (presetLiftLabel 0 a) :=
      congrArg (fun I => interiorFixedLiftColumn208 (windowRow 0) false I (presetLiftLabel 0 a))
        panelOneInitialPivot_label
    _ = panelOneRecordedColumnAt a := panelOneInteriorEntry_eq a


end PeriodicAcoustic.Class63
