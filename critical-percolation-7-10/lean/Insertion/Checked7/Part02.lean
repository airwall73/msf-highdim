module

public import Insertion.Checked7.Part01

@[expose] public section

namespace C710.BallCount.Grid.Fast.Ball7
open Finset

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem block1487 : Check 12 6 (many cos48 48 18 1 start)
    469787432826325198421995 527820538695460378742492 598962621919571861153712 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 6 (many cos48 48 18 1 start)
      (fun i => ([416687258320569089246771, 3930804590863841110729, 93173777098601958697, 1872760799059191993, 152866470035306023, 19154123920281972, 1336203488437838] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1488.1
    · exact block1535.1
    · exact block1554.1
    · exact block1555.1
    · exact block1556.1
    · exact block1557.1
    · exact block1558.1
  · refine merge cos48 48 (charge 2240 4 2) 11 6 (many cos48 48 18 1 start)
      (fun i => ([474923350233592689531824, 3922445774516649406989, 91446454002458526312, 1872696773238240759, 156449831275444187, 19708364487204034, 1382473665881988] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1488.2.1
    · exact block1535.2.1
    · exact block1554.2.1
    · exact block1555.2.1
    · exact block1556.2.1
    · exact block1557.2.1
    · exact block1558.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 6 (many cos48 48 18 1 start)
      (fun i => ([546189122269119016696164, 3920500005735735021139, 89756248317168971450, 1873183715616641904, 160125586061538223, 20279194221934272, 1430346091291539] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1488.2.2
    · exact block1535.2.2
    · exact block1554.2.2
    · exact block1555.2.2
    · exact block1556.2.2
    · exact block1557.2.2
    · exact block1558.2.2


theorem block1562 : Check 9 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
    1590344014448363035084 1608938179139272865169 1630729515825585318240 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([1030983311111028608498, 41761336262542790429, 3228504467868849261, 154051799068696704, 3537681974629661, 109802701333] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1563.1
    · exact block1564.1
    · exact block1565.1
    · exact block1566.1
    · exact block1567.1
    · exact block1568.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([1062541843917227267123, 40805600951504949803, 3150172547039509508, 150682323381881410, 3485430528276375, 109768846778] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1563.2.1
    · exact block1564.2.1
    · exact block1565.2.1
    · exact block1566.2.1
    · exact block1567.2.1
    · exact block1568.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([1096963761629114808158, 39874946386364854173, 3073764431176358280, 147387396966324103, 3433972711770297, 109735002661] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1563.2.2
    · exact block1564.2.2
    · exact block1565.2.2
    · exact block1566.2.2
    · exact block1567.2.2
    · exact block1568.2.2


theorem block1561 : Check 10 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
    2371120550535041118200 2372486702643304962591 2377448224454648886706 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([1590344014448363035084, 65929869006613899122, 2917929574502758713, 58154130329802899, 1180883596714600, 433185197104483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1562.1
    · exact block1569.1
    · exact block1570.1
    · exact block1571.1
    · exact block1572.1
    · exact block1573.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([1608938179139272865169, 64448564959052185203, 2859112768717917462, 57357165061852895, 1195709014771735, 441663708236766] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1562.2.1
    · exact block1569.2.1
    · exact block1570.2.1
    · exact block1571.2.1
    · exact block1572.2.1
    · exact block1573.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([1630729515825585318240, 63002144881070143921, 2801504890725780997, 56572437628372684, 1210741472300214, 450308164908048] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1562.2.2
    · exact block1569.2.2
    · exact block1570.2.2
    · exact block1571.2.2
    · exact block1572.2.2
    · exact block1573.2.2


theorem block1560 : Check 11 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
    3207929547213272791700 3193156660723544214827 3182318085592350508472 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([2371120550535041118200, 75955714754650570614, 1813677041234629778, 48653776224244798, 9679120506368653, 1191741996615630] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1561.1
    · exact block1574.1
    · exact block1575.1
    · exact block1576.1
    · exact block1577.1
    · exact block1578.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([2372486702643304962591, 74433140680135054818, 1788931696963967817, 49367438057247289, 9906333129487314, 1230678293475723] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1561.2.1
    · exact block1574.2.1
    · exact block1575.2.1
    · exact block1576.2.1
    · exact block1577.2.1
    · exact block1578.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([2377448224454648886706, 72942463583454731063, 1764641261121588992, 50097062854357961, 10139268191355643, 1270886707301973] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1561.2.2
    · exact block1574.2.2
    · exact block1575.2.2
    · exact block1576.2.2
    · exact block1577.2.2
    · exact block1578.2.2


theorem block1559 : Check 12 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
    4018936522526577461356 3993667530639538038963 3972602840633366346414 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([3207929547213272791700, 72698088140189521592, 1694258686149109071, 182617798878636334, 20082094653052025, 1242343215938193] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1560.1
    · exact block1579.1
    · exact block1580.1
    · exact block1581.1
    · exact block1582.1
    · exact block1583.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([3193156660723544214827, 71557394592661204736, 1707105136826938345, 186978148186377298, 20667313469269644, 1283799495390238] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1560.2.1
    · exact block1579.2.1
    · exact block1580.2.1
    · exact block1581.2.1
    · exact block1582.2.1
    · exact block1583.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 13 1 (many cos48 48 18 1 start))
      (fun i => ([3182318085592350508472, 70440378321427922427, 1720519232891325057, 191451852974018775, 21270022755697149, 1326639147073046] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1560.2.2
    · exact block1579.2.2
    · exact block1580.2.2
    · exact block1581.2.2
    · exact block1582.2.2
    · exact block1583.2.2


theorem block1584 : Check 12 4 (many cos48 48 13 2 (many cos48 48 18 1 start))
    75722787755588721815 75361784343143652514 75025092746431759071 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 2 (many cos48 48 18 1 start))
      (fun i => ([56329188228949010295, 1704875405836401579, 211741046711002473, 20465244801530806, 1120207827215859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1585.1
    · exact block1586.1
    · exact block1587.1
    · exact block1588.1
    · exact block1589.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 2 (many cos48 48 18 1 start))
      (fun i => ([55637236650461143226, 1728481618541839566, 216845789070682529, 21059531871651721, 1155674172409812] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1585.2.1
    · exact block1586.2.1
    · exact block1587.2.1
    · exact block1588.2.1
    · exact block1589.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 2 (many cos48 48 18 1 start))
      (fun i => ([54960472148718923751, 1752757166513723305, 222083437611663928, 21671392141350853, 1192263399992957] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1585.2.2
    · exact block1586.2.2
    · exact block1587.2.2
    · exact block1588.2.2
    · exact block1589.2.2


theorem block1486 : Check 13 6 (many cos48 48 18 1 start)
    523210283131549325112623 580932635653989978937160 651816239927388493666172 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 6 (many cos48 48 18 1 start)
      (fun i => ([469787432826325198421995, 4018936522526577461356, 75722787755588721815, 3541996044382789567, 340577223877247357, 19562573029477074, 482104944196107] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1487.1
    · exact block1559.1
    · exact block1584.1
    · exact block1590.1
    · exact block1591.1
    · exact block1592.1
    · exact block1593.1
  · refine merge cos48 48 (charge 2240 4 2) 12 6 (many cos48 48 18 1 start)
      (fun i => ([527820538695460378742492, 3993667530639538038963, 75361784343143652514, 3616919948336712301, 349103730329186373, 20083078680842215, 492064795690208] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1487.2.1
    · exact block1559.2.1
    · exact block1584.2.1
    · exact block1590.2.1
    · exact block1591.2.1
    · exact block1592.2.1
    · exact block1593.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 6 (many cos48 48 18 1 start)
      (fun i => ([598962621919571861153712, 3972602840633366346414, 75025092746431759071, 3693766882780678796, 357853959431229682, 20617506123805102, 502230408695322] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1487.2.2
    · exact block1559.2.2
    · exact block1584.2.2
    · exact block1590.2.2
    · exact block1591.2.2
    · exact block1592.2.2
    · exact block1593.2.2


theorem block1598 : Check 9 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
    1312649903055282784738 1322491701510807168381 1334361985923121061289 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([835711949330607873680, 36241350702465564257, 2632692748472155177, 113181273169071810, 2023488965052776, 11118450096704] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1599.1
    · exact block1600.1
    · exact block1601.1
    · exact block1602.1
    · exact block1603.1
    · exact block1604.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([855767974213855009945, 35467838463672738558, 2575075130303834281, 111025061275076598, 1999695613272293, 11153031359073] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1599.2.1
    · exact block1600.2.1
    · exact block1601.2.1
    · exact block1602.2.1
    · exact block1603.2.1
    · exact block1604.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([877614813684600955423, 34712654234995900441, 2518733266769277514, 108910575028311872, 1976190105991886, 11187720178133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1599.2.2
    · exact block1600.2.2
    · exact block1601.2.2
    · exact block1602.2.2
    · exact block1603.2.2
    · exact block1604.2.2


theorem block1597 : Check 10 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
    1946331127971524362848 1943515126566386324733 1942991792059708938957 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([1312649903055282784738, 54340910268409481867, 2178763555520196332, 36976786961988730, 1829927760267973, 532588548699060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1598.1
    · exact block1605.1
    · exact block1606.1
    · exact block1607.1
    · exact block1608.1
    · exact block1609.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([1322491701510807168381, 53232371920184955572, 2140123300539553031, 36610542893787675, 1856466358896449, 544159122898421] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1598.2.1
    · exact block1605.2.1
    · exact block1606.2.1
    · exact block1607.2.1
    · exact block1608.2.1
    · exact block1609.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([1334361985923121061289, 52147393922658024470, 2102185720646949381, 36249661672860118, 1883421950867156, 555981069733619] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1598.2.2
    · exact block1605.2.2
    · exact block1606.2.2
    · exact block1607.2.2
    · exact block1608.2.2
    · exact block1609.2.2


theorem block1596 : Check 11 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
    2599051656443712038612 2585218439230400941593 2573891339649669165539 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([1946331127971524362848, 59469934175304594330, 1310328153641122180, 58504603967768512, 11115156193752007, 1202492517975117] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1597.1
    · exact block1610.1
    · exact block1611.1
    · exact block1612.1
    · exact block1613.1
    · exact block1614.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([1943515126566386324733, 58407779198304881750, 1297784317097883344, 59545206134434542, 11384859943298868, 1241959713493525] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1597.2.1
    · exact block1610.2.1
    · exact block1611.2.1
    · exact block1612.2.1
    · exact block1613.2.1
    · exact block1614.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([1942991792059708938957, 57365690309086677247, 1285500876446385276, 60608027066300963, 11661502041964315, 1282722268025651] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1597.2.2
    · exact block1610.2.2
    · exact block1611.2.2
    · exact block1612.2.2
    · exact block1613.2.2
    · exact block1614.2.2


theorem block1595 : Check 12 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
    3246215921035332418794 3226672959966083520725 3209823201400248760693 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([2599051656443712038612, 56290894670105730455, 1657870395996542386, 203936604581200930, 19882252235046454, 1093547043799671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1596.1
    · exact block1615.1
    · exact block1616.1
    · exact block1617.1
    · exact block1618.1
    · exact block1619.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([2585218439230400941593, 55588917901583424446, 1679756460913816304, 208785792012484586, 20451649656457073, 1127748430635931] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1596.2.1
    · exact block1615.2.1
    · exact block1616.2.1
    · exact block1617.2.1
    · exact block1618.2.1
    · exact block1619.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([2573891339649669165539, 54902009900577281389, 1702269203021236320, 213759565981729653, 21037659022603526, 1163019487833567] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1596.2.2
    · exact block1615.2.2
    · exact block1616.2.2
    · exact block1617.2.2
    · exact block1618.2.2
    · exact block1619.2.2


theorem block1620 : Check 12 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 18 1 start)))
    64390060768039574756 64422198500261783733 64474478685975132986 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 18 1 start)))
      (fun i => ([43845868084120622124, 1798866792958168339, 229465772128778288, 19713904499842199, 952179072998540] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1621.1
    · exact block1622.1
    · exact block1623.1
    · exact block1624.1
    · exact block1625.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 18 1 start)))
      (fun i => ([43479209321865757717, 1830006996400591408, 234941890212170438, 20270275566774811, 979938997650643] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1621.2.1
    · exact block1622.2.1
    · exact block1623.2.1
    · exact block1624.2.1
    · exact block1625.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 18 1 start)))
      (fun i => ([43122693091636728706, 1861912196888293291, 240557930129540220, 20842548884874836, 1008508237943620] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1621.2.2
    · exact block1622.2.2
    · exact block1623.2.2
    · exact block1624.2.2
    · exact block1625.2.2


theorem block1594 : Check 13 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
    4069793788282715428954 4054535377109525625615 4042269118171836903633 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([3246215921035332418794, 64390060768039574756, 3780921352367775021, 338359892050136314, 17018283825250504, 317231320166135] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1595.1
    · exact block1620.1
    · exact block1626.1
    · exact block1627.1
    · exact block1628.1
    · exact block1629.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([3226672959966083520725, 64422198500261783733, 3862777246425162657, 346547527478920797, 17440236146009181, 322537306980095] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1595.2.1
    · exact block1620.2.1
    · exact block1626.2.1
    · exact block1627.2.1
    · exact block1628.2.1
    · exact block1629.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 14 1 (many cos48 48 18 1 start))
      (fun i => ([3209823201400248760693, 64474478685975132986, 3946638132444840179, 354941182791358665, 17872702067651829, 327932041323950] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1595.2.2
    · exact block1620.2.2
    · exact block1626.2.2
    · exact block1627.2.2
    · exact block1628.2.2
    · exact block1629.2.2


theorem block1631 : Check 12 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
    57005599801879344116 57326665912577699695 57665946069442623914 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
      (fun i => ([34871424516415522668, 1966638676770816152, 241572145168379845, 18466227402024745, 775944399461507] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1632.1
    · exact block1633.1
    · exact block1634.1
    · exact block1635.1
    · exact block1636.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
      (fun i => ([34741059250784094887, 2004013716752958928, 247242547224977085, 18966699917869563, 796337312416083] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1632.2.1
    · exact block1633.2.1
    · exact block1634.2.1
    · exact block1635.2.1
    · exact block1636.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
      (fun i => ([34618179677244443842, 2042250527323397685, 253054113147460962, 19480849974808704, 817266179878561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1632.2.2
    · exact block1633.2.2
    · exact block1634.2.2
    · exact block1635.2.2
    · exact block1636.2.2


theorem block1630 : Check 13 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
    97375513640427433316 98578437161770040383 99820382308563866226 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
      (fun i => ([57005599801879344116, 4007098216922348432, 327257547955783670, 14252605152303961, 178974209797932] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1631.1
    · exact block1637.1
    · exact block1638.1
    · exact block1639.1
    · exact block1640.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
      (fun i => ([57326665912577699695, 4093244226365328846, 334852089585513358, 14577118733391356, 181218046804121] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1631.2.1
    · exact block1637.2.1
    · exact block1638.2.1
    · exact block1639.2.1
    · exact block1640.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 2 (many cos48 48 18 1 start))
      (fun i => ([57665946069442623914, 4181415581585280787, 342628563565036860, 14909069394809495, 183490015262971] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1631.2.2
    · exact block1637.2.2
    · exact block1638.2.2
    · exact block1639.2.2
    · exact block1640.2.2


theorem block1485 : Check 14 6 (many cos48 48 18 1 start)
    578953906036166700654119 636587902733633649103616 707421904093042393130576 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 6 (many cos48 48 18 1 start)
      (fun i => ([523210283131549325112623, 4069793788282715428954, 97375513640427433316, 6166957535589544781, 315322656115121849, 6110618637422263, 42888418795498] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1486.1
    · exact block1594.1
    · exact block1630.1
    · exact block1641.1
    · exact block1642.1
    · exact block1643.1
    · exact block1644.1
  · refine merge cos48 48 (charge 2240 4 2) 13 6 (many cos48 48 18 1 start)
      (fun i => ([580932635653989978937160, 4054535377109525625615, 98578437161770040383, 6298210179853582233, 321783860798909386, 6207505654994392, 42627642029733] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1486.2.1
    · exact block1594.2.1
    · exact block1630.2.1
    · exact block1641.2.1
    · exact block1642.2.1
    · exact block1643.2.1
    · exact block1644.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 6 (many cos48 48 18 1 start)
      (fun i => ([651816239927388493666172, 4042269118171836903633, 99820382308563866226, 6432419212079198134, 328380333022250219, 6305956453940819, 42368450879000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1486.2.2
    · exact block1594.2.2
    · exact block1630.2.2
    · exact block1641.2.2
    · exact block1642.2.2
    · exact block1643.2.2
    · exact block1644.2.2


theorem block1650 : Check 9 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
    1092078813590525316352 1097892325173658786181 1105060098105290551721 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([692209303417966499600, 30864764068793442492, 2114313071145246095, 81988886205224547, 1112407206166337, 38848934477416] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1651.1
    · exact block1652.1
    · exact block1653.1
    · exact block1654.1
    · exact block1655.1
    · exact block1656.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([705856457531737638367, 30258455013694415443, 2072780039161013049, 80633477512891472, 1102341678210552, 39075101509672] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1651.2.1
    · exact block1652.2.1
    · exact block1653.2.1
    · exact block1654.2.1
    · exact block1655.2.1
    · exact block1656.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([720692859124933898015, 29665161255895938785, 2032072622256974624, 79300926865179644, 1092371239711008, 39302585219648] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1651.2.2
    · exact block1652.2.2
    · exact block1653.2.2
    · exact block1654.2.2
    · exact block1655.2.2
    · exact block1656.2.2


theorem block1649 : Check 10 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
    1599756024302581691922 1596443430283031826635 1594656923087031703019 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([1092078813590525316352, 44104890015747060309, 1609988202591639066, 25073020839420601, 2547408693302908, 598377759447785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1650.1
    · exact block1657.1
    · exact block1658.1
    · exact block1659.1
    · exact block1660.1
    · exact block1661.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([1097892325173658786181, 43292825167075441451, 1585019568239650625, 24944590148731476, 2586427297167075, 612166042522402] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1650.2.1
    · exact block1657.2.1
    · exact block1658.2.1
    · exact block1659.2.1
    · exact block1660.2.1
    · exact block1661.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([1105060098105290551721, 42496309228690360289, 1560452273453548355, 24818911763367870, 2626101376975920, 626272045878469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1650.2.2
    · exact block1657.2.2
    · exact block1658.2.2
    · exact block1659.2.2
    · exact block1660.2.2
    · exact block1661.2.2


theorem block1648 : Check 11 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
    2107382324174243401842 2096724908674368941747 2087727720059278954743 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([1599756024302581691922, 46151550483853597096, 990196229521879064, 68949266731969984, 11875632987718747, 1154808583608685] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1649.1
    · exact block1662.1
    · exact block1663.1
    · exact block1664.1
    · exact block1665.1
    · exact block1666.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([1596443430283031826635, 45423985625663540660, 985273218695182098, 70240562693914957, 12166328787663166, 1191939636505461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1649.2.1
    · exact block1662.2.1
    · exact block1663.2.1
    · exact block1664.2.1
    · exact block1665.2.1
    · exact block1666.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([1594656923087031703019, 44708867086510452098, 980521515411231347, 71559218397634870, 12464494404040852, 1230264579981847] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1649.2.2
    · exact block1662.2.2
    · exact block1663.2.2
    · exact block1664.2.2
    · exact block1665.2.2
    · exact block1666.2.2


theorem block1647 : Check 12 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
    2634720041710638912838 2621581125402831285275 2610240445116979796763 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([2107382324174243401842, 44145766711041308954, 1681784458776849964, 213550260192507040, 18692764689169951, 913440136695738] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1648.1
    · exact block1667.1
    · exact block1668.1
    · exact block1669.1
    · exact block1670.1
    · exact block1671.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([2096724908674368941747, 43744464878990962800, 1709097104234483259, 218513265566362848, 19206975303800709, 939515611259394] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1648.2.1
    · exact block1667.2.1
    · exact block1668.2.1
    · exact block1669.2.1
    · exact block1670.2.1
    · exact block1671.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([2087727720059278954743, 43353185796170018794, 1737077677795608030, 223599943333695306, 19735522289271609, 966335448093115] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1648.2.2
    · exact block1667.2.2
    · exact block1668.2.2
    · exact block1669.2.2
    · exact block1670.2.2
    · exact block1671.2.2


theorem block1672 : Check 12 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
    56374223229209471602 56650371852879540890 56943970010031304573 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([35026420267743280650, 1893862379489398288, 233643872018741933, 18038580685519183, 763525947786525] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1673.1
    · exact block1674.1
    · exact block1675.1
    · exact block1676.1
    · exact block1677.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([34874887030758200306, 1929100141495254420, 239060259205759167, 18521956318689118, 783429188939590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1673.2.1
    · exact block1674.2.1
    · exact block1675.2.1
    · exact block1676.2.1
    · exact block1677.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([34730727963860624789, 1965144149515718636, 244609937794683941, 19018397588603841, 803851258574575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1673.2.2
    · exact block1674.2.2
    · exact block1675.2.2
    · exact block1676.2.2
    · exact block1677.2.2


theorem block1646 : Check 13 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
    3379702564843673241658 3373214451481561145095 3368789775464681925165 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([2634720041710638912838, 56374223229209471602, 3866740523319048174, 318097885875071492, 13964676161213477, 177029539840260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1647.1
    · exact block1672.1
    · exact block1678.1
    · exact block1679.1
    · exact block1680.1
    · exact block1681.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([2621581125402831285275, 56650371852879540890, 3948755086995895437, 325391533080818060, 14279323063270536, 179236830360805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1647.2.1
    · exact block1672.2.1
    · exact block1678.2.1
    · exact block1679.2.1
    · exact block1680.2.1
    · exact block1681.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([2610240445116979796763, 56943970010031304573, 4032677510617475558, 332857928529231427, 14601105597412501, 181471642454566] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1647.2.2
    · exact block1672.2.2
    · exact block1678.2.2
    · exact block1679.2.2
    · exact block1680.2.2
    · exact block1681.2.2


theorem block1683 : Check 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
    51794129529406529040 52278202456627308803 52778871246914438810 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([28839011888030203336, 2084625064977587548, 239314597010493119, 16409931359377289, 590561862732326] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1684.1
    · exact block1685.1
    · exact block1686.1
    · exact block1687.1
    · exact block1688.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([28858662815175371331, 2124734028845762065, 244731005045713907, 16826812864110782, 604079871072635] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1684.2.1
    · exact block1685.2.1
    · exact block1686.2.1
    · exact block1687.2.1
    · exact block1688.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([28884425201613887930, 2165723705843938725, 250276288166973239, 17254342675574300, 617907307706609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1684.2.2
    · exact block1685.2.2
    · exact block1686.2.2
    · exact block1687.2.2
    · exact block1688.2.2


theorem block1682 : Check 13 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
    91629197366864309664 92945676651249277331 94297300068076419978 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([51794129529406529040, 4036547962518296831, 299317787334721077, 11183055552247796, 74966475385666] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1683.1
    · exact block1689.1
    · exact block1690.1
    · exact block1691.1
    · exact block1692.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([52278202456627308803, 4120116831898671067, 305841120627355009, 11410733424859123, 75573423786740] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1683.2.1
    · exact block1689.2.1
    · exact block1690.2.1
    · exact block1691.2.1
    · exact block1692.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 18 1 start)))
      (fun i => ([52778871246914438810, 4205547745280107234, 312510372216083908, 11643092536120918, 76185286202508] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1683.2.2
    · exact block1689.2.2
    · exact block1690.2.2
    · exact block1691.2.2
    · exact block1692.2.2


theorem block1645 : Check 14 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
    4552411831805200912258 4564206865057605902717 4578524044561728932153 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([3379702564843673241658, 91629197366864309664, 5872152882733706115, 265110313045327224, 3974063135677349, 138371532998860] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1646.1
    · exact block1682.1
    · exact block1693.1
    · exact block1694.1
    · exact block1695.1
    · exact block1696.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([3373214451481561145095, 92945676651249277331, 5990046861790874683, 270092504568718210, 4024907251330060, 136863947285481] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1646.2.1
    · exact block1682.2.1
    · exact block1693.2.1
    · exact block1694.2.1
    · exact block1695.2.1
    · exact block1696.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 15 1 (many cos48 48 18 1 start))
      (fun i => ([3368789775464681925165, 94297300068076419978, 6110430093754740017, 275170213982062115, 4076445229294165, 135372787022004] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1646.2.2
    · exact block1682.2.2
    · exact block1693.2.2
    · exact block1694.2.2
    · exact block1695.2.2
    · exact block1696.2.2


theorem block1699 : Check 12 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
    48365056442724823938 48949483472120933663 49549256837904477593 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([24865649094149804378, 2187772884811276491, 230776639592387036, 14121003985906705, 419549519906513] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1700.1
    · exact block1701.1
    · exact block1702.1
    · exact block1703.1
    · exact block1704.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([24988355773492136911, 2229168178892119322, 235769163324429810, 14452508551032045, 427629629531331] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1700.2.1
    · exact block1701.2.1
    · exact block1702.2.1
    · exact block1703.2.1
    · exact block1704.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([25116513728313349393, 2271431075741609830, 240874261768489507, 14791824235907261, 435865354091815] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1700.2.2
    · exact block1701.2.2
    · exact block1702.2.2
    · exact block1703.2.2
    · exact block1704.2.2


theorem block1698 : Check 13 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
    86902302624677203626 88249218792031643375 89627440674390653833 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([48365056442724823938, 3986444442239852965, 265819788543617942, 8305773392831887, 14435651006561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1699.1
    · exact block1705.1
    · exact block1706.1
    · exact block1707.1
    · exact block1708.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([48949483472120933663, 4065005364719624380, 271205182060916126, 8454257610662660, 14486821907658] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1699.2.1
    · exact block1705.2.1
    · exact block1706.2.1
    · exact block1707.2.1
    · exact block1708.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([49549256837904477593, 4145216037106861989, 276702043335136219, 8605434025026717, 14538174197258] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1699.2.2
    · exact block1705.2.2
    · exact block1706.2.2
    · exact block1707.2.2
    · exact block1708.2.2


theorem block1697 : Check 14 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
    135876997363238493082 138133561963170770047 140439121862035065769 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([86902302624677203626, 5466039107642945884, 215004908982469464, 2551888440660171, 287726983583111] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1698.1
    · exact block1709.1
    · exact block1710.1
    · exact block1711.1
    · exact block1712.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([88249218792031643375, 5568694592594026510, 218665435788177506, 2571390396842458, 283217423230987] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1698.2.1
    · exact block1709.2.1
    · exact block1710.2.1
    · exact block1711.2.1
    · exact block1712.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 2 (many cos48 48 18 1 start))
      (fun i => ([89627440674390653833, 5673369056124798706, 222389616719943520, 2591171272001225, 278778541458663] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1698.2.2
    · exact block1709.2.2
    · exact block1710.2.2
    · exact block1711.2.2
    · exact block1712.2.2


theorem block1484 : Check 15 6 (many cos48 48 18 1 start)
    642728754556812159625431 700656245535958379209200 771817244329255930050712 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 6 (many cos48 48 18 1 start)
      (fun i => ([578953906036166700654119, 4552411831805200912258, 135876997363238493082, 5994491212757854384, 137593163628740424, 5516765516938242, 1351951520810838] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1485.1
    · exact block1645.1
    · exact block1697.1
    · exact block1713.1
    · exact block1714.1
    · exact block1715.1
    · exact block1716.1
  · refine merge cos48 48 (charge 2240 4 2) 14 6 (many cos48 48 18 1 start)
      (fun i => ([636587902733633649103616, 4564206865057605902717, 138133561963170770047, 6096014546655557119, 139025415864456645, 5388876510297893, 1306441888705326] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1485.2.1
    · exact block1645.2.1
    · exact block1697.2.1
    · exact block1713.2.1
    · exact block1714.2.1
    · exact block1715.2.1
    · exact block1716.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 6 (many cos48 48 18 1 start)
      (fun i => ([707421904093042393130576, 4578524044561728932153, 140439121862035065769, 6199352896547451536, 140485010516550360, 5264198279619225, 1262464209915075] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1485.2.2
    · exact block1645.2.2
    · exact block1697.2.2
    · exact block1713.2.2
    · exact block1714.2.2
    · exact block1715.2.2
    · exact block1716.2.2


theorem block1723 : Check 9 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    918820094037954369581 922808661647116738234 927746857077097871512 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([584747154501483783873, 26134236855037128614, 1697641742412383438, 59656010235754661, 627313301286595, 69856457520674] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1724.1
    · exact block1725.1
    · exact block1726.1
    · exact block1727.1
    · exact block1728.1
    · exact block1729.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([594712260205328096618, 25663411638905189004, 1667660328381779963, 58796833108794260, 623404922979918, 70402341363088] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1724.2.1
    · exact block1725.2.1
    · exact block1726.2.1
    · exact block1727.2.1
    · exact block1728.2.1
    · exact block1729.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([605512528617809330724, 25201786482675393554, 1638215111243435084, 57950331868011079, 619526920577551, 70952490940984] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1724.2.2
    · exact block1725.2.2
    · exact block1726.2.2
    · exact block1727.2.2
    · exact block1728.2.2
    · exact block1729.2.2


theorem block1722 : Check 10 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    1326408737635025876345 1323800487052049538506 1322254424079800320540 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([918820094037954369581, 35775462094680288514, 1200464958335907303, 19299191990614765, 3142458028950183, 627884852097927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1723.1
    · exact block1730.1
    · exact block1731.1
    · exact block1732.1
    · exact block1733.1
    · exact block1734.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([922808661647116738234, 35180355198653657616, 1184205720397541346, 19301476222509117, 3191997465738885, 642709607335316] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1723.2.1
    · exact block1730.2.1
    · exact block1731.2.1
    · exact block1732.2.1
    · exact block1733.2.1
    · exact block1734.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([927746857077097871512, 34595548099465235002, 1168179485237874012, 19305785004748907, 3242393723202885, 657884384343599] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1723.2.2
    · exact block1730.2.2
    · exact block1731.2.2
    · exact block1732.2.2
    · exact block1733.2.2
    · exact block1734.2.2


theorem block1721 : Check 11 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    1726590439841672390913 1719103015351262695100 1712764660882930112948 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([1326408737635025876345, 36106527485886308272, 799651217318720063, 76733473404645889, 11970388172482942, 1064679027010089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1722.1
    · exact block1735.1
    · exact block1736.1
    · exact block1737.1
    · exact block1738.1
    · exact block1739.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([1323800487052049538506, 35606319902513266213, 799242636047589880, 78171647154396393, 12259639399234471, 1097528371450942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1722.2.1
    · exact block1735.2.1
    · exact block1736.2.1
    · exact block1737.2.1
    · exact block1738.2.1
    · exact block1739.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([1322254424079800320540, 35113962833274144060, 798968147748107860, 79639804527584047, 12556170981627015, 1131391241473514] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1722.2.2
    · exact block1735.2.2
    · exact block1736.2.2
    · exact block1737.2.2
    · exact block1738.2.2
    · exact block1739.2.2


theorem block1720 : Check 12 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    2168729029294295937443 2160739413436208385740 2154006824541531398758 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([1726590439841672390913, 35585558441963447201, 1699709705640219513, 211563518945658123, 16827979691623750, 728028637429505] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1721.1
    · exact block1740.1
    · exact block1741.1
    · exact block1742.1
    · exact block1743.1
    · exact block1744.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([1719103015351262695100, 35375848201004420856, 1729238650177962118, 216291934364403617, 17264069667096958, 746554539467230] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1721.2.1
    · exact block1740.2.1
    · exact block1741.2.1
    · exact block1742.2.1
    · exact block1743.2.1
    · exact block1744.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([1712764660882930112948, 35173289961212410537, 1759430365371009327, 221132826744880109, 17711570404996691, 765551863958230] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1721.2.2
    · exact block1740.2.2
    · exact block1741.2.2
    · exact block1742.2.2
    · exact block1743.2.2
    · exact block1744.2.2


theorem block1745 : Check 12 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
    50419503393430720893 50819338140310336950 51234335639098119081 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([29013290858432742845, 1934573854717511945, 225612317379633131, 15801577919392346, 579724170383267] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1746.1
    · exact block1747.1
    · exact block1748.1
    · exact block1749.1
    · exact block1750.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([28991721834918324078, 1970659342316896717, 230608010089136962, 16195731194235590, 592870406375823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1746.2.1
    · exact block1747.2.1
    · exact block1748.2.1
    · exact block1749.2.1
    · exact block1750.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([28975964030756161081, 2007524048038736858, 235720224824362540, 16599774754865476, 606314755729184] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1746.2.2
    · exact block1747.2.2
    · exact block1748.2.2
    · exact block1749.2.2
    · exact block1750.2.2


theorem block1719 : Check 13 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    2847763805042206797853 2847338119735427840112 2848399074980442559544 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([2168729029294295937443, 50419503393430720893, 3778674744742946295, 285256567883286854, 10872136713954676, 76739253327415] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1720.1
    · exact block1745.1
    · exact block1751.1
    · exact block1752.1
    · exact block1753.1
    · exact block1754.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([2160739413436208385740, 50819338140310336950, 3855194143596517609, 291348428457462753, 11090113790681207, 77367887620741] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1720.2.1
    · exact block1745.2.1
    · exact block1751.2.1
    · exact block1752.2.1
    · exact block1753.2.1
    · exact block1754.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([2154006824541531398758, 51234335639098119081, 3933386966201534503, 297573988751620154, 11312503078107532, 78001671574218] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1720.2.2
    · exact block1745.2.2
    · exact block1751.2.2
    · exact block1752.2.2
    · exact block1753.2.2
    · exact block1754.2.2


theorem block1756 : Check 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
    47567814347452915132 48113724762996772998 48674301941928500701 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([24815485773073368092, 2111982552606119880, 225157512090521478, 13936607715420267, 419776029038999] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1757.1
    · exact block1758.1
    · exact block1759.1
    · exact block1760.1
    · exact block1761.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([24918843777798216598, 2151503815681719893, 229984604322876937, 14261692272928345, 427862703877733] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1757.2.1
    · exact block1758.2.1
    · exact block1759.2.1
    · exact block1760.2.1
    · exact block1761.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([25027455600074936013, 2191847012735192392, 234919671433710418, 14594388842578802, 436105162528366] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1757.2.2
    · exact block1758.2.2
    · exact block1759.2.2
    · exact block1760.2.2
    · exact block1761.2.2


theorem block1755 : Check 13 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
    85066883608713920100 86348498442918415302 87660062373215818517 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([47567814347452915132, 3871551447722902523, 260920847602370806, 8259510205178680, 15813153447980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1756.1
    · exact block1762.1
    · exact block1763.1
    · exact block1764.1
    · exact block1765.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([48113724762996772998, 3947191593123093689, 266165718987211579, 8406554063566585, 15871825605261] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1756.2.1
    · exact block1762.2.1
    · exact block1763.2.1
    · exact block1764.2.1
    · exact block1765.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([48674301941928500701, 4024408090712317085, 271518364185649276, 8556252302684391, 15930715456125] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1756.2.2
    · exact block1762.2.2
    · exact block1763.2.2
    · exact block1764.2.2
    · exact block1765.2.2


theorem block1718 : Check 14 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    3928859891474788087397 3945511021168675030740 3964030791444176933298 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([2847763805042206797853, 85066883608713920100, 5331481925038468122, 211945868473959554, 2543286207157369, 276280294187807] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1719.1
    · exact block1755.1
    · exact block1766.1
    · exact block1767.1
    · exact block1768.1
    · exact block1769.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([2847338119735427840112, 86348498442918415302, 5430797461296215807, 215528208773077383, 2563208539989918, 272036474031914] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1719.2.1
    · exact block1755.2.1
    · exact block1766.2.1
    · exact block1767.2.1
    · exact block1768.2.1
    · exact block1769.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([2848399074980442559544, 87660062373215818517, 5532051421293232277, 219172397677406507, 2583407684146911, 267857841332002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1719.2.2
    · exact block1755.2.2
    · exact block1766.2.2
    · exact block1767.2.2
    · exact block1768.2.2
    · exact block1769.2.2


theorem block1772 : Check 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
    45061389930372328813 45660790010613964881 46273639282767524202 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([22187977275300144893, 2178107930307425644, 211411829978683794, 11572539932049345, 271500956174292] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1773.1
    · exact block1774.1
    · exact block1775.1
    · exact block1776.1
    · exact block1777.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([22361105152289476969, 2217530681587934259, 215701996997552346, 11818133972343101, 275699410298644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1773.2.1
    · exact block1774.2.1
    · exact block1775.2.1
    · exact block1776.2.1
    · exact block1777.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([22539117680605824490, 2257732631379843793, 220082270901082433, 12068957652405023, 279962788750640] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1773.2.2
    · exact block1774.2.2
    · exact block1775.2.2
    · exact block1776.2.2
    · exact block1777.2.2


theorem block1771 : Check 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
    80553915021422747437 81806803716513460217 83085807927238241146 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([45061389930372328813, 3740056623291332922, 224514909912938722, 5740624654106178, 892367364264] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1772.1
    · exact block1778.1
    · exact block1779.1
    · exact block1780.1
    · exact block1781.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([45660790010613964881, 3808945214948921778, 228663522695217633, 5828536759296121, 891582838878] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1772.2.1
    · exact block1778.2.1
    · exact block1779.2.1
    · exact block1780.2.1
    · exact block1781.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([46273639282767524202, 3879177335696621806, 232890230627736026, 5917817845250830, 890799003207] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1772.2.2
    · exact block1778.2.2
    · exact block1779.2.2
    · exact block1780.2.2
    · exact block1781.2.2


theorem block1770 : Check 14 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
    123335553126840166853 125317295825431077017 127338174904872769842 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([80553915021422747437, 4842739717492389172, 165452261794259829, 1916017825982010, 472094499040364] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1771.1
    · exact block1782.1
    · exact block1783.1
    · exact block1784.1
    · exact block1785.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([81806803716513460217, 4926416760425700745, 167939789744577811, 1912527142636840, 462637692360281] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1771.2.1
    · exact block1782.2.1
    · exact block1783.2.1
    · exact block1784.2.1
    · exact block1785.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 18 1 start)))
      (fun i => ([83085807927238241146, 5011604182034537398, 170465978378604053, 1909253598182080, 453370320619105] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1771.2.2
    · exact block1782.2.2
    · exact block1783.2.2
    · exact block1784.2.2
    · exact block1785.2.2


theorem block1717 : Check 15 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
    5373732779723862513487 5413305669879186404254 5455191676903529112718 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([3928859891474788087397, 123335553126840166853, 5054485956282787313, 107971109205780293, 8089046797434038, 1659570284503705] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1718.1
    · exact block1770.1
    · exact block1786.1
    · exact block1787.1
    · exact block1788.1
    · exact block1789.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([3945511021168675030740, 125317295825431077017, 5131517797393372132, 108492785934569898, 7880330241376497, 1597789574687702] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1718.2.1
    · exact block1770.2.1
    · exact block1786.2.1
    · exact block1787.2.1
    · exact block1788.2.1
    · exact block1789.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 16 1 (many cos48 48 18 1 start))
      (fun i => ([3964030791444176933298, 127338174904872769842, 5209820407392103639, 109036216508938257, 7677461419358646, 1538308771143225] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1718.2.2
    · exact block1770.2.2
    · exact block1786.2.2
    · exact block1787.2.2
    · exact block1788.2.2
    · exact block1789.2.2


theorem block1793 : Check 12 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
    42085798857691337301 42667117856309639179 43259960524557520296 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([20289745720402869157, 2122573703160013167, 188408014332233237, 9100967993811182, 152512014550456] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1794.1
    · exact block1795.1
    · exact block1796.1
    · exact block1797.1
    · exact block1798.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([20489813286429664235, 2158898093381235573, 191955408073998267, 9272550288701364, 154276238480519] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1794.2.1
    · exact block1795.2.1
    · exact block1796.2.1
    · exact block1797.2.1
    · exact block1798.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([20694273630491396112, 2195894727560219409, 195571494343514504, 9447382356601898, 156060870547505] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1794.2.2
    · exact block1795.2.2
    · exact block1796.2.2
    · exact block1797.2.2
    · exact block1798.2.2


theorem block1792 : Check 13 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
    74000810213532224677 75124129366040069531 76268626378865669416 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([42085798857691337301, 3425362014324642215, 183095908923914739, 3665559230622801, 32220730616643] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1793.1
    · exact block1799.1
    · exact block1800.1
    · exact block1801.1
    · exact block1802.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([42667117856309639179, 3483782539036062565, 186143641475236439, 3712218387058017, 32050853149922] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1793.2.1
    · exact block1799.2.1
    · exact block1800.2.1
    · exact block1801.2.1
    · exact block1802.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([43259960524557520296, 3543252642179252719, 189242965649970421, 3759482229174294, 31881871328741] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1793.2.2
    · exact block1799.2.2
    · exact block1800.2.2
    · exact block1801.2.2
    · exact block1802.2.2


theorem block1791 : Check 14 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
    110443741203301847237 112129925411331580955 113846488362193467888 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([74000810213532224677, 4177731385020043420, 122617344263583160, 2099240170902670, 692997613399620] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1792.1
    · exact block1803.1
    · exact block1804.1
    · exact block1805.1
    · exact block1806.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([75124129366040069531, 4243520956689552518, 124186601584533550, 2072828755095065, 676214598952750] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1792.2.1
    · exact block1803.2.1
    · exact block1804.2.1
    · exact block1805.2.1
    · exact block1806.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([76268626378865669416, 4310391807720895598, 125777880859438387, 2046905386437380, 659838035507265] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1792.2.2
    · exact block1803.2.2
    · exact block1804.2.2
    · exact block1805.2.2
    · exact block1806.2.2


theorem block1790 : Check 15 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
    146374920149287819525 148486924082325888795 150637197468602450960 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([110443741203301847237, 4164497365626777200, 92372086879284850, 11461671933012319, 1968527125782755] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1791.1
    · exact block1807.1
    · exact block1808.1
    · exact block1809.1
    · exact block1810.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([112129925411331580955, 4220066607943323287, 92069976316057413, 11142649618979747, 1888849253436983] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1791.2.1
    · exact block1807.2.1
    · exact block1808.2.1
    · exact block1809.2.1
    · exact block1810.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 2 (many cos48 48 18 1 start))
      (fun i => ([113846488362193467888, 4276500136748917109, 91793381033442177, 10833391406330727, 1812396413278168] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1791.2.2
    · exact block1807.2.2
    · exact block1808.2.2
    · exact block1809.2.2
    · exact block1810.2.2


theorem block1483 : Check 16 6 (many cos48 48 18 1 start)
    716708673923848152028071 775240126672409545654316 847035357822841617083904 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 6 (many cos48 48 18 1 start)
      (fun i => ([642728754556812159625431, 5373732779723862513487, 146374920149287819525, 4119954388436688530, 197299684498457525, 30705048532064401, 2981338198698961] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1484.1
    · exact block1717.1
    · exact block1790.1
    · exact block1811.1
    · exact block1812.1
    · exact block1813.1
    · exact block1814.1
  · refine merge cos48 48 (charge 2240 4 2) 15 6 (many cos48 48 18 1 start)
      (fun i => ([700656245535958379209200, 5413305669879186404254, 148486924082325888795, 4143854036218549954, 192157068031908952, 29593564496023184, 2833538367401155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1484.2.1
    · exact block1717.2.1
    · exact block1790.2.1
    · exact block1811.2.1
    · exact block1812.2.1
    · exact block1813.2.1
    · exact block1814.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 6 (many cos48 48 18 1 start)
      (fun i => ([771817244329255930050712, 5455191676903529112718, 150637197468602450960, 4168793478346313547, 187188486985322574, 28525901092286984, 2693065712249012] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1484.2.2
    · exact block1717.2.2
    · exact block1790.2.2
    · exact block1811.2.2
    · exact block1812.2.2
    · exact block1813.2.2
    · exact block1814.2.2


theorem block1822 : Check 9 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    785428981666221490528 788553563428122075536 792376835478592358092 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([503877864717487749906, 22270825296218281467, 1381400676620139118, 44396168763951354, 400963113435281, 95824111075951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1823.1
    · exact block1824.1
    · exact block1825.1
    · exact block1826.1
    · exact block1827.1
    · exact block1828.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([511624212762151439424, 21901556643290648424, 1359301174819849672, 43833222940533189, 399811882153445, 96701701726071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1823.2.1
    · exact block1824.2.1
    · exact block1825.2.1
    · exact block1826.2.1
    · exact block1827.2.1
    · exact block1828.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([519988127454145295144, 21538908077079937246, 1337560023002528575, 43277621698785596, 398672538683196, 97587329657629] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1823.2.2
    · exact block1824.2.2
    · exact block1825.2.2
    · exact block1826.2.2
    · exact block1827.2.2
    · exact block1828.2.2


theorem block1821 : Check 10 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    1117771373877845229452 1116022968739364336790 1115049327736736800882 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([785428981666221490528, 29392746772536617454, 919053184545851228, 16881248635449491, 3528063670316885, 626628748818912] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1822.1
    · exact block1829.1
    · exact block1830.1
    · exact block1831.1
    · exact block1832.1
    · exact block1833.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([788553563428122075536, 28947990698527974935, 908144067769658242, 16955916200920506, 3584215441721061, 641408867651777] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1822.2.1
    · exact block1829.2.1
    · exact block1830.2.1
    · exact block1831.2.1
    · exact block1832.2.1
    · exact block1833.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([792376835478592358092, 28510249997369071203, 897376810513564191, 17032540331556269, 3641342926910842, 656537601056070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1822.2.2
    · exact block1829.2.2
    · exact block1830.2.2
    · exact block1831.2.2
    · exact block1832.2.2
    · exact block1833.2.2


theorem block1820 : Check 11 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    1441507380819988130016 1436460634303737805056 1432247978133817018474 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1117771373877845229452, 28884608716042537870, 687254234824739355, 80568203266753055, 11547698825966144, 952444415950367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1821.1
    · exact block1834.1
    · exact block1835.1
    · exact block1836.1
    · exact block1837.1
    · exact block1838.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1116022968739364336790, 28532315384768442137, 689350963877149728, 82045352002882718, 11818476116853213, 980216000755728] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1821.2.1
    · exact block1834.2.1
    · exact block1835.2.1
    · exact block1836.2.1
    · exact block1837.2.1
    · exact block1838.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1115049327736736800882, 28185192146953380224, 691564704421592073, 83552412551703699, 12095827889602704, 1008797355569381] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1821.2.2
    · exact block1834.2.2
    · exact block1835.2.2
    · exact block1836.2.2
    · exact block1837.2.2
    · exact block1838.2.2


theorem block1819 : Check 12 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    1822439696880961825896 1817975623142876826972 1814433012952641233990 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1441507380819988130016, 29653974970277398572, 1678572605601215834, 200731841055687427, 14665413097286829, 558806309785510] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1820.1
    · exact block1839.1
    · exact block1840.1
    · exact block1841.1
    · exact block1842.1
    · exact block1843.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1436460634303737805056, 29558343807878745038, 1707811279251124742, 204991922499966689, 15018324402199165, 571244941666048] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1820.2.1
    · exact block1839.2.1
    · exact block1840.2.1
    · exact block1841.2.1
    · exact block1842.2.1
    · exact block1843.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1432247978133817018474, 29468161861789800934, 1737663450968459218, 209347604662703161, 15379788185178902, 583960448664763] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1820.2.2
    · exact block1839.2.2
    · exact block1840.2.2
    · exact block1841.2.2
    · exact block1842.2.2
    · exact block1843.2.2


theorem block1844 : Check 12 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    45558619086130078615 45997454939275842705 46449194979970876514 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([24870656680491230279, 1904189715165990950, 209126993900935232, 13396174761445838, 419952395138022] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1845.1
    · exact block1846.1
    · exact block1847.1
    · exact block1848.1
    · exact block1849.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([24919454315070663297, 1938606175915917166, 213492315786978456, 13702716595663186, 428044183071074] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1845.2.1
    · exact block1846.2.1
    · exact block1847.2.1
    · exact block1848.2.1
    · exact block1849.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([24973038474055832154, 1973722759726792358, 217953002000181939, 14016303434824859, 436291886371467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1845.2.2
    · exact block1846.2.2
    · exact block1847.2.2
    · exact block1848.2.2
    · exact block1849.2.2


theorem block1818 : Check 13 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    2440422325042809813342 2443449286383984553710 2447589852962590273138 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1822439696880961825896, 45558619086130078615, 3550086557970692238, 246786459607721337, 8117695234919297, 20081072133158] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1819.1
    · exact block1844.1
    · exact block1850.1
    · exact block1851.1
    · exact block1852.1
    · exact block1853.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1817975623142876826972, 45997454939275842705, 3617673625863162679, 251633627447827352, 8260416703264809, 20165054231864] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1819.2.1
    · exact block1844.2.1
    · exact block1850.2.1
    · exact block1851.2.1
    · exact block1852.2.1
    · exact block1853.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([1814433012952641233990, 46449194979970876514, 3686638116415559385, 256578288954735447, 8405680710465692, 20249387556484] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1819.2.2
    · exact block1844.2.2
    · exact block1850.2.2
    · exact block1851.2.2
    · exact block1852.2.2
    · exact block1853.2.2


theorem block1855 : Check 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    43607166325244801354 44145834041655579192 44696933804763102453 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([21961021912549608098, 2048600817322109412, 203622736060873335, 11435010893667005, 279491253750860] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1856.1
    · exact block1857.1
    · exact block1858.1
    · exact block1859.1
    · exact block1860.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([22102017827575813376, 2085099583648676706, 207701591474220821, 11676228723273132, 283876897769515] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1856.2.1
    · exact block1857.2.1
    · exact block1858.2.1
    · exact block1859.2.1
    · exact block1860.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([22247543440277034805, 2122311383347460818, 211865179919145138, 11922552434349910, 288331359231292] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1856.2.2
    · exact block1857.2.2
    · exact block1858.2.2
    · exact block1859.2.2
    · exact block1860.2.2


theorem block1854 : Check 13 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    77581357064103858338 78738284113797855336 79919503113204491469 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([43607166325244801354, 3565695078362658985, 219286141416908472, 5805018435835585, 133000327691] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1855.1
    · exact block1861.1
    · exact block1862.1
    · exact block1863.1
    · exact block1864.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([44145834041655579192, 3630583069704492556, 223299019872243694, 5893965946543206, 132955194028] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1855.2.1
    · exact block1861.2.1
    · exact block1862.2.1
    · exact block1863.2.1
    · exact block1864.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([44696933804763102453, 3696723360322176563, 227386780541789174, 5984298946869545, 132910075681] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1855.2.2
    · exact block1861.2.2
    · exact block1862.2.2
    · exact block1863.2.2
    · exact block1864.2.2


theorem block1817 : Check 14 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    3415993662617868782906 3433972648967785460286 3453368152819095534892 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([2440422325042809813342, 77581357064103858338, 4662936696620297507, 163452022781807011, 1877880189901194, 434588483494672] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1818.1
    · exact block1854.1
    · exact block1865.1
    · exact block1866.1
    · exact block1867.1
    · exact block1868.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([2443449286383984553710, 78738284113797855336, 4742631159614131390, 165893592203879324, 1876853052452765, 426232523454078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1818.2.1
    · exact block1854.2.1
    · exact block1865.2.1
    · exact block1866.2.1
    · exact block1867.2.1
    · exact block1868.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([2447589852962590273138, 79919503113204491469, 4823749684423070937, 168372782464531704, 1876019489325481, 418037225904212] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1818.2.2
    · exact block1854.2.2
    · exact block1865.2.2
    · exact block1866.2.2
    · exact block1867.2.2
    · exact block1868.2.2


theorem block1871 : Check 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    41439398370630807415 41998253757945889599 42568278490375878489 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([20110418287233131919, 2070642026389590274, 186214502459126843, 9130042766555906, 158402795757505] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1872.1
    · exact block1873.1
    · exact block1874.1
    · exact block1875.1
    · exact block1876.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([20297712388096298111, 2105911528633099947, 189708695484785617, 9302378825594975, 160270420681119] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1872.2.1
    · exact block1873.2.1
    · exact block1874.2.1
    · exact block1875.2.1
    · exact block1876.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([20489247077776068929, 2141831528806816835, 193270382801672466, 9477982308004295, 162160065562391] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1872.2.2
    · exact block1873.2.2
    · exact block1874.2.2
    · exact block1875.2.2
    · exact block1876.2.2


theorem block1870 : Check 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    72871596656596686679 73962703304838432287 75074437303647801969 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([41439398370630807415, 3366539396128125752, 182488136399569452, 3741326279127819, 27837651194762] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1871.1
    · exact block1877.1
    · exact block1878.1
    · exact block1879.1
    · exact block1880.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([41998253757945889599, 3423777938298503093, 185521901332825589, 3789287163584335, 27701205125318] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1871.2.1
    · exact block1877.2.1
    · exact block1878.2.1
    · exact block1879.2.1
    · exact block1880.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([42568278490375878489, 3482042305168140361, 188606973624314590, 3837873690553870, 27565427845412] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1871.2.2
    · exact block1877.2.2
    · exact block1878.2.2
    · exact block1879.2.2
    · exact block1880.2.2


theorem block1869 : Check 14 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    108935443398871086783 110582496217752151383 112259239750924422529 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([72871596656596686679, 4129397002393493080, 123052407952329143, 2024058116303442, 665192034302868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1870.1
    · exact block1881.1
    · exact block1882.1
    · exact block1883.1
    · exact block1884.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([73962703304838432287, 4194274830407807720, 124633365352277539, 2000094415484038, 649404993819199] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1870.2.1
    · exact block1881.2.1
    · exact block1882.2.1
    · exact block1883.2.1
    · exact block1884.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([75074437303647801969, 4260216753635930505, 126236426291734399, 1976572035577163, 633992628067608] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1870.2.2
    · exact block1881.2.2
    · exact block1882.2.2
    · exact block1883.2.2
    · exact block1884.2.2


theorem block1816 : Check 15 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    4678791115075076968992 4715400875908674700812 4753760907345856272006 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([3415993662617868782906, 108935443398871086783, 4130055483754357904, 91238356047515312, 11006217898140453, 1913537583454403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1817.1
    · exact block1869.1
    · exact block1885.1
    · exact block1886.1
    · exact block1887.1
    · exact block1888.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([3433972648967785460286, 110582496217752151383, 4185208709740260267, 90997711435684947, 10703882145504728, 1837152726941938] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1817.2.1
    · exact block1869.2.1
    · exact block1885.2.1
    · exact block1886.2.1
    · exact block1887.2.1
    · exact block1888.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([3453368152819095534892, 112259239750924422529, 4241214252378864462, 90781137132495406, 10410672592372588, 1763817011640432] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1817.2.2
    · exact block1869.2.2
    · exact block1885.2.2
    · exact block1886.2.2
    · exact block1887.2.2
    · exact block1888.2.2


theorem block1892 : Check 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    38459120754464720142 38979098268217079025 39508368103004804398 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([18586957478340757686, 1972530866784638950, 161316342994862421, 6849814464849158, 70627943436231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1893.1
    · exact block1894.1
    · exact block1895.1
    · exact block1896.1
    · exact block1897.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([18785083666178308729, 2003983041659261130, 164092098822015535, 6962530328833192, 71182907102892] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1893.2.1
    · exact block1894.2.1
    · exact block1895.2.1
    · exact block1896.2.1
    · exact block1897.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([18986959240587889486, 2035973913666027960, 166916750401049320, 7077114617518252, 71742231432718] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1893.2.2
    · exact block1894.2.2
    · exact block1895.2.2
    · exact block1896.2.2
    · exact block1897.2.2


theorem block1891 : Check 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    66022337373547482950 66968874381108941409 67931612527640510662 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([38459120754464720142, 3006541100013070601, 143273296131289812, 2210981121184914, 98582246832829] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1892.1
    · exact block1898.1
    · exact block1899.1
    · exact block1900.1
    · exact block1901.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([38979098268217079025, 3053424761265841767, 145390229921034955, 2232803326723242, 97674887821599] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1892.2.1
    · exact block1898.2.1
    · exact block1899.2.1
    · exact block1900.2.1
    · exact block1901.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([39508368103004804398, 3101075691164370256, 147538961755665869, 2254856221915632, 96775880216446] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1892.2.2
    · exact block1898.2.2
    · exact block1899.2.2
    · exact block1900.2.2
    · exact block1901.2.2


theorem block1890 : Check 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    95978590314846491494 97336806094609402553 98717380763993319750 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([66022337373547482950, 3464698152274230738, 88734958399126380, 2952411036433074, 909473022516947] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1891.1
    · exact block1902.1
    · exact block1903.1
    · exact block1904.1
    · exact block1905.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([66968874381108941409, 3513759472446050561, 89622631489413518, 2898881485866423, 884285664900418] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1891.2.1
    · exact block1902.2.1
    · exact block1903.2.1
    · exact block1904.2.1
    · exact block1905.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([67931612527640510662, 3563548024145863850, 90522575778449804, 2846421587037776, 859795857368385] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1891.2.2
    · exact block1902.2.2
    · exact block1903.2.2
    · exact block1904.2.2
    · exact block1905.2.2


theorem block1889 : Check 15 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
    125355499307625330110 126969077372256387177 128611043690950628606 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([95978590314846491494, 3339161306403372898, 89579220906262697, 14950228876423984, 2206869734748951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1890.1
    · exact block1906.1
    · exact block1907.1
    · exact block1908.1
    · exact block1909.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([97336806094609402553, 3376199816953346537, 88521877329149239, 14510911988895163, 2112406404749086] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1890.2.1
    · exact block1906.2.1
    · exact block1907.2.1
    · exact block1908.2.1
    · exact block1909.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 18 1 start)))
      (fun i => ([98717380763993319750, 3413817562723063756, 87500973138031365, 14085852681335667, 2021986503581544] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1890.2.2
    · exact block1906.2.2
    · exact block1907.2.2
    · exact block1908.2.2
    · exact block1909.2.2


theorem block1815 : Check 16 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
    6096194710538987298060 6148333945720895348574 6202573585504180449010 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([4678791115075076968992, 125355499307625330110, 3544155522682551914, 239615214688364106, 35196714957542499, 3044597146325719] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1816.1
    · exact block1889.1
    · exact block1910.1
    · exact block1911.1
    · exact block1912.1
    · exact block1913.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([4715400875908674700812, 126969077372256387177, 3545517522784161023, 232727481854921928, 33885614170479088, 2892109258070431] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1816.2.1
    · exact block1889.2.1
    · exact block1910.2.1
    · exact block1911.2.1
    · exact block1912.2.1
    · exact block1913.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 17 1 (many cos48 48 18 1 start))
      (fun i => ([4753760907345856272006, 128611043690950628606, 3547953373597660884, 226075101383926595, 32627323952409363, 2747258687643092] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1816.2.2
    · exact block1889.2.2
    · exact block1910.2.2
    · exact block1911.2.2
    · exact block1912.2.2
    · exact block1913.2.2


theorem block1918 : Check 12 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
    34703264014406896625 35152063060979286913 35608104668577338222 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([17010383950260257737, 1789992574318683560, 134024011937276001, 4876372146212295, 19954651484559] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1919.1
    · exact block1920.1
    · exact block1921.1
    · exact block1922.1
    · exact block1923.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([17196361104882650257, 1816327594400919022, 136105047512991430, 4944982972436620, 20037841219895] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1919.2.1
    · exact block1920.2.1
    · exact block1921.2.1
    · exact block1922.2.1
    · exact block1923.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([17385449121625666350, 1843076299053329646, 138219040108782370, 5014570308436453, 20121377768208] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1919.2.2
    · exact block1920.2.2
    · exact block1921.2.2
    · exact block1922.2.2
    · exact block1923.2.2


theorem block1917 : Check 13 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
    57883325944005682649 58655721175964042353 59440084073816432974 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([34703264014406896625, 2569226328152620020, 107543857000566039, 1313873548963361, 197173924838336] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1918.1
    · exact block1924.1
    · exact block1925.1
    · exact block1926.1
    · exact block1927.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([35152063060979286913, 2605488490634333951, 108932173619898351, 1320757103057072, 194612233418569] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1918.2.1
    · exact block1924.2.1
    · exact block1925.2.1
    · exact block1926.2.1
    · exact block1927.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([35608104668577338222, 2642286133918136676, 110338747514648118, 1327720386403997, 192083823594913] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1918.2.2
    · exact block1924.2.2
    · exact block1925.2.2
    · exact block1926.2.2
    · exact block1927.2.2


theorem block1916 : Check 14 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
    81920997444889414057 82979093722935048929 84053158033144197606 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([57883325944005682649, 2791571850864799493, 64373566896232435, 4436161093362200, 1135870841760414] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1917.1
    · exact block1928.1
    · exact block1929.1
    · exact block1930.1
    · exact block1931.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([58655721175964042353, 2826587045989053202, 64751921595047966, 4344302672842037, 1100773452905287] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1917.2.1
    · exact block1928.2.1
    · exact block1929.2.1
    · exact block1930.2.1
    · exact block1931.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([59440084073816432974, 2862068355512162090, 65138106709851885, 4254512047641258, 1066760541843901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1917.2.2
    · exact block1928.2.2
    · exact block1929.2.2
    · exact block1930.2.2
    · exact block1931.2.2


theorem block1915 : Check 15 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
    106161352123762360817 107328172345247155609 108516315367438137222 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([81920997444889414057, 2651188730872455515, 99660384377873768, 18761372993509710, 2414479439501343] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1916.1
    · exact block1932.1
    · exact block1933.1
    · exact block1934.1
    · exact block1935.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([82979093722935048929, 2672924498949765199, 97789838453150820, 18181960305349299, 2306486129199240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1916.2.1
    · exact block1932.2.1
    · exact block1933.2.1
    · exact block1934.2.1
    · exact block1935.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([84053158033144197606, 2695075379160045836, 95974523734597268, 17622267568014539, 2203323075423328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1916.2.2
    · exact block1932.2.2
    · exact block1933.2.2
    · exact block1934.2.2
    · exact block1935.2.2


theorem block1914 : Check 16 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
    140138743183430870545 140886170695006318081 141674567907339176510 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([106161352123762360817, 3205908283068275756, 292615434023783406, 39335387170585017, 3038874318298837] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1915.1
    · exact block1936.1
    · exact block1937.1
    · exact block1938.1
    · exact block1939.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([107328172345247155609, 3186291865544724373, 283778968250242164, 37836849608247565, 2886812495727092] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1915.2.1
    · exact block1936.2.1
    · exact block1937.2.1
    · exact block1938.2.1
    · exact block1939.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 2 (many cos48 48 18 1 start))
      (fun i => ([108516315367438137222, 3167950838283182881, 275249289181575952, 36399535577826283, 2742359674207021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1915.2.2
    · exact block1936.2.2
    · exact block1937.2.2
    · exact block1938.2.2
    · exact block1939.2.2


theorem block1482 : Check 17 6 (many cos48 48 18 1 start)
    799352108490001230379203 858528362433150206854736 930997034038452190457200 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 6 (many cos48 48 18 1 start)
      (fun i => ([716708673923848152028071, 6096194710538987298060, 140138743183430870545, 5770230505153608738, 613635398649486783, 52701751935488217, 2270871989227782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1483.1
    · exact block1815.1
    · exact block1914.1
    · exact block1940.1
    · exact block1941.1
    · exact block1942.1
    · exact block1943.1
  · refine merge cos48 48 (charge 2240 4 2) 16 6 (many cos48 48 18 1 start)
      (fun i => ([775240126672409545654316, 6148333945720895348574, 140886170695006318081, 5643331673121186194, 592785921442736996, 50611741143755036, 2172300692035870] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1483.2.1
    · exact block1815.2.1
    · exact block1914.2.1
    · exact block1940.2.1
    · exact block1941.2.1
    · exact block1942.2.1
    · exact block1943.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 6 (many cos48 48 18 1 start)
      (fun i => ([847035357822841617083904, 6202573585504180449010, 141674567907339176510, 5521249778378189150, 572722508698203291, 48608104042420078, 2078008059901340] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1483.2.2
    · exact block1815.2.2
    · exact block1914.2.2
    · exact block1940.2.2
    · exact block1941.2.2
    · exact block1942.2.2
    · exact block1943.2.2


theorem block1952 : Check 9 5 (many cos48 48 18 2 start)
    684848761902096232576 687508153610450692638 690706211538621042136 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 18 2 start)
      (fun i => ([443235181136968356412, 19280797727655574854, 1150872349250497195, 34278421802737619, 309996018778946, 113627900966082] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1953.1
    · exact block1954.1
    · exact block1955.1
    · exact block1956.1
    · exact block1957.1
    · exact block1958.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 18 2 start)
      (fun i => ([449568129676410362002, 18984055713895586426, 1133994790341905377, 33889865786319339, 310169356357717, 114761562315213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1953.2.1
    · exact block1954.2.1
    · exact block1955.2.1
    · exact block1956.2.1
    · exact block1957.2.1
    · exact block1958.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 18 2 start)
      (fun i => ([456380004318868330006, 18692246740615370385, 1117368336831732611, 33505865503826861, 310351136629823, 115906534161535] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1953.2.2
    · exact block1954.2.2
    · exact block1955.2.2
    · exact block1956.2.2
    · exact block1957.2.2
    · exact block1958.2.2


theorem block1951 : Check 10 5 (many cos48 48 18 2 start)
    962731310310191326112 961659528704171972112 961180387696918789754 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 18 2 start)
      (fun i => ([684848761902096232576, 24705028229853084068, 731022262721796277, 15943841149639875, 3706503294060816, 604626412385828] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1952.1
    · exact block1959.1
    · exact block1960.1
    · exact block1961.1
    · exact block1962.1
    · exact block1963.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 18 2 start)
      (fun i => ([687508153610450692638, 24361181237913859849, 723349425632466911, 16057228820272506, 3765139468367510, 618632068525102] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1952.2.1
    · exact block1959.2.1
    · exact block1960.2.1
    · exact block1961.2.1
    · exact block1962.2.1
    · exact block1963.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 18 2 start)
      (fun i => ([690706211538621042136, 24022335983157650401, 715769208103177563, 16172632396286299, 3824782774633997, 632962153766169] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1952.2.2
    · exact block1959.2.2
    · exact block1960.2.2
    · exact block1961.2.2
    · exact block1962.2.2
    · exact block1963.2.2


theorem block1950 : Check 11 5 (many cos48 48 18 2 start)
    1233189529495158454060 1229802339822729076026 1227050865289084112646 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 18 2 start)
      (fun i => ([962731310310191326112, 23844285938985494274, 616482914755971463, 80796864557618919, 10818865209561661, 837025734340009] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1951.1
    · exact block1964.1
    · exact block1965.1
    · exact block1966.1
    · exact block1967.1
    · exact block1968.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 18 2 start)
      (fun i => ([961659528704171972112, 23585886329035855313, 619828306489138186, 82228973162749009, 11062267512327060, 859884832091807] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1951.2.1
    · exact block1964.2.1
    · exact block1965.2.1
    · exact block1966.2.1
    · exact block1967.2.1
    · exact block1968.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 18 2 start)
      (fun i => ([961180387696918789754, 23331101465529244738, 623279273850967221, 83688987709162863, 11311314792363064, 883368209753516] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1951.2.2
    · exact block1964.2.2
    · exact block1965.2.2
    · exact block1966.2.2
    · exact block1967.2.2
    · exact block1968.2.2


theorem block1949 : Check 12 5 (many cos48 48 18 2 start)
    1568740245898672176076 1566443667352626106084 1564854562575315096208 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 18 2 start)
      (fun i => ([1233189529495158454060, 25507939965384470280, 1616381555845280856, 184994760938265134, 12538424895568903, 418739035970688] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1950.1
    · exact block1969.1
    · exact block1970.1
    · exact block1971.1
    · exact block1972.1
    · exact block1973.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 18 2 start)
      (fun i => ([1229802339822729076026, 25475653349697506897, 1643757653457212220, 188694002742235613, 12816377673095329, 426795668968654] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1950.2.1
    · exact block1969.2.1
    · exact block1970.2.1
    · exact block1971.2.1
    · exact block1972.2.1
    · exact block1973.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 18 2 start)
      (fun i => ([1227050865289084112646, 25447712524628376017, 1671673157452502642, 192471043534035045, 13100525313696710, 435007313393041] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1950.2.2
    · exact block1969.2.2
    · exact block1970.2.2
    · exact block1971.2.2
    · exact block1972.2.2
    · exact block1973.2.2


theorem block1974 : Check 12 4 (many cos48 48 13 1 (many cos48 48 18 2 start))
    41316670272035921637 41744163878358904696 42182396573298297784 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 18 2 start))
      (fun i => ([21894183315171780293, 1816484208437919194, 188722181940798352, 11143060350494642, 293936972862425] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1975.1
    · exact block1976.1
    · exact block1977.1
    · exact block1978.1
    · exact block1979.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 18 2 start))
      (fun i => ([21975367191872450416, 1847781230912239849, 192406808323754950, 11375148518857218, 298667925936607] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1975.2.1
    · exact block1976.2.1
    · exact block1977.2.1
    · exact block1978.2.1
    · exact block1979.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 18 2 start))
      (fun i => ([22060552069881188544, 1879676246715959455, 196166337332469994, 11612088541290294, 303475024304021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1975.2.2
    · exact block1976.2.2
    · exact block1977.2.2
    · exact block1978.2.2
    · exact block1979.2.2


theorem block1948 : Check 13 5 (many cos48 48 18 2 start)
    2128831522120852681022 2133421567814142904548 2138875665678903868104 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 18 2 start)
      (fun i => ([1568740245898672176076, 41316670272035921637, 3243418594672255760, 208936695608977639, 5910972003311819, 509560871923] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1949.1
    · exact block1974.1
    · exact block1980.1
    · exact block1981.1
    · exact block1982.1
    · exact block1983.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 18 2 start)
      (fun i => ([1566443667352626106084, 41744163878358904696, 3301029121555391718, 212686973314735532, 6001532921767024, 509899746197] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1949.2.1
    · exact block1974.2.1
    · exact block1980.2.1
    · exact block1981.2.1
    · exact block1982.2.1
    · exact block1983.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 18 2 start)
      (fun i => ([1564854562575315096208, 42182396573298297784, 3359728954537873929, 216506032411192281, 6093503356904847, 510238845833] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1949.2.2
    · exact block1974.2.2
    · exact block1980.2.2
    · exact block1981.2.2
    · exact block1982.2.2
    · exact block1983.2.2


theorem block1985 : Check 12 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
    39732532577266942785 40226495936855232556 40730655180166973929 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
      (fun i => ([19748380420788850609, 1922221110288152987, 179554646001367067, 9195680192167983, 175625249417701] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1986.1
    · exact block1987.1
    · exact block1988.1
    · exact block1989.1
    · exact block1990.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
      (fun i => ([19898616827592740436, 1954484301546318094, 182888704039925423, 9369715610767112, 177806274324352] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1986.2.1
    · exact block1987.2.1
    · exact block1988.2.1
    · exact block1989.2.1
    · exact block1990.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
      (fun i => ([20052697126237162801, 1987336489047276757, 186286668687013202, 9547058215941862, 180014384571290] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1986.2.2
    · exact block1987.2.2
    · exact block1988.2.2
    · exact block1989.2.2
    · exact block1990.2.2


theorem block1984 : Check 13 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
    69742348425797538609 70739965986516743908 71756664580853345969 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
      (fun i => ([39732532577266942785, 3194265729930969870, 180361709593219892, 3960503743014847, 17053691817772] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1985.1
    · exact block1991.1
    · exact block1992.1
    · exact block1993.1
    · exact block1994.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
      (fun i => ([40226495936855232556, 3248058561346175173, 183347436805206416, 4012226994794305, 16988233358639] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1985.2.1
    · exact block1991.2.1
    · exact block1992.2.1
    · exact block1993.2.1
    · exact block1994.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 18 2 start))
      (fun i => ([40730655180166973929, 3302808279266098670, 186383500456644989, 4064637099363917, 16923026153600] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1985.2.2
    · exact block1991.2.2
    · exact block1992.2.2
    · exact block1993.2.2
    · exact block1994.2.2


theorem block1947 : Check 14 5 (many cos48 48 18 2 start)
    2995731018174665488064 3012910381479400326972 3031186948066548529018 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 18 2 start)
      (fun i => ([2128831522120852681022, 69742348425797538609, 3984446863957765303, 124153851798146271, 1837534370043175, 588323252239161] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1948.1
    · exact block1984.1
    · exact block1995.1
    · exact block1996.1
    · exact block1997.1
    · exact block1998.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 18 2 start)
      (fun i => ([2133421567814142904548, 70739965986516743908, 4046601772201456600, 125763482725178716, 1819980606006755, 575182673027552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1948.2.1
    · exact block1984.2.1
    · exact block1995.2.1
    · exact block1996.2.1
    · exact block1997.2.1
    · exact block1998.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 18 2 start)
      (fun i => ([2138875665678903868104, 71756664580853345969, 4109769705136967045, 127395415231747185, 1802755199808839, 562335597126172] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1948.2.2
    · exact block1984.2.2
    · exact block1995.2.2
    · exact block1996.2.2
    · exact block1997.2.2
    · exact block1998.2.2


theorem block2001 : Check 12 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
    37589621559370119745 38081821522086207801 38582950899498460431 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([18291275095709786745, 1903838350306225627, 160043327871980298, 7040167725767373, 82151566152806] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2002.1
    · exact block2003.1
    · exact block2004.1
    · exact block2005.1
    · exact block2006.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([18471516870603672953, 1934099256283016047, 162797864078755693, 7157384247429096, 82847963158673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2002.2.1
    · exact block2003.2.1
    · exact block2004.2.1
    · exact block2005.2.1
    · exact block2006.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([18655316300762513743, 1964877924971357766, 165601012667418158, 7276565335342010, 83550263506528] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2002.2.2
    · exact block2003.2.2
    · exact block2004.2.2
    · exact block2005.2.2
    · exact block2006.2.2


theorem block2000 : Check 13 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
    64733821714635917841 65646409457835104801 66574746215183945223 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([37589621559370119745, 2948206467945769550, 145054898734092426, 2373214994079665, 80497641929637] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2001.1
    · exact block2007.1
    · exact block2008.1
    · exact block2009.1
    · exact block2010.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([38081821522086207801, 2994192352867950535, 147210215287512340, 2397709390869642, 79827837323001] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2001.2.1
    · exact block2007.2.1
    · exact block2008.2.1
    · exact block2009.2.1
    · exact block2010.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([38582950899498460431, 3040931913615512564, 149398100138754983, 2422468304214470, 79163606025103] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2001.2.2
    · exact block2007.2.2
    · exact block2008.2.2
    · exact block2009.2.2
    · exact block2010.2.2


theorem block1999 : Check 14 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
    94545385006742806529 95869783666412717561 97216080914337829015 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([64733821714635917841, 3441238313652070952, 90973498177712472, 2651527508412093, 840246647252173] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2000.1
    · exact block2011.1
    · exact block2012.1
    · exact block2013.1
    · exact block2014.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([65646409457835104801, 3490103388072596765, 91919400529763342, 2606112879920019, 817867445317364] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2000.2.1
    · exact block2011.2.1
    · exact block2012.2.1
    · exact block2013.2.1
    · exact block2014.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 18 2 start))
      (fun i => ([66574746215183945223, 3539694440587464705, 92877981157073907, 2561571187395245, 796084292984034] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2000.2.2
    · exact block2011.2.2
    · exact block2012.2.2
    · exact block2013.2.2
    · exact block2014.2.2


theorem block1946 : Check 15 5 (many cos48 48 18 2 start)
    4082631601097285362074 4114461129327782956414 4147633478742874744264 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 18 2 start)
      (fun i => ([2995731018174665488064, 94545385006742806529, 3335133624756537548, 85901018055749494, 13780957945444937, 2088430776086010] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1947.1
    · exact block1999.1
    · exact block2015.1
    · exact block2016.1
    · exact block2017.1
    · exact block2018.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 18 2 start)
      (fun i => ([3012910381479400326972, 95869783666412717561, 3372888781912292951, 85029842196425758, 13386589741537217, 2001417272709306] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1947.2.1
    · exact block1999.2.1
    · exact block2015.2.1
    · exact block2016.2.1
    · exact block2017.2.1
    · exact block2018.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 18 2 start)
      (fun i => ([3031186948066548529018, 97216080914337829015, 3411218766824274369, 84190241695969731, 13004682395042825, 1918029146748308] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1947.2.2
    · exact block1999.2.2
    · exact block2015.2.2
    · exact block2016.2.2
    · exact block2017.2.2
    · exact block2018.2.2


theorem block2022 : Check 12 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
    34487256205290340442 34929714828769742307 35379368961978061697 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([16906111485344741506, 1773277056712519047, 134754360571059982, 5013796651768951, 23882480212535] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2023.1
    · exact block2024.1
    · exact block2025.1
    · exact block2026.1
    · exact block2027.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([17086724580445795483, 1799417538769642462, 136855858136885767, 5085171252407248, 23991425282299] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2023.2.1
    · exact block2024.2.1
    · exact block2025.2.1
    · exact block2026.2.1
    · exact block2027.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([17270402988700267705, 1825969842040366754, 138990803518485961, 5157573082310689, 24100867328428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2023.2.2
    · exact block2024.2.2
    · exact block2025.2.2
    · exact block2026.2.2
    · exact block2027.2.2


theorem block2021 : Check 13 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
    57699420386464373490 58467305034203192603 59247157981788812017 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([34487256205290340442, 2567187267955663707, 109499892490870348, 1367366943320346, 182054722598998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2022.1
    · exact block2028.1
    · exact block2029.1
    · exact block2030.1
    · exact block2031.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([34929714828769742307, 2603563138815158402, 110924790065510787, 1375425980398794, 179781372947674] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2022.2.1
    · exact block2028.2.1
    · exact block2029.2.1
    · exact block2030.2.1
    · exact block2031.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([35379368961978061697, 2640478563553641362, 112368568936134810, 1383571073065920, 177536411017159] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2022.2.2
    · exact block2028.2.2
    · exact block2029.2.2
    · exact block2030.2.2
    · exact block2031.2.2


theorem block2020 : Check 14 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
    81897931554675282602 82956279833027207627 84030652643812176177 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([57699420386464373490, 2809377187499644191, 65510566949784694, 4179190478551902, 1094122881578879] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2021.1
    · exact block2032.1
    · exact block2033.1
    · exact block2034.1
    · exact block2035.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([58467305034203192603, 2844839095581861262, 65928058200066424, 4094178462774524, 1060932909921624] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2021.2.1
    · exact block2032.2.1
    · exact block2033.2.1
    · exact block2034.2.1
    · exact block2035.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([59247157981788812017, 2880774990396799597, 66353389567497023, 4011043539110669, 1028749748593589] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2021.2.2
    · exact block2032.2.2
    · exact block2033.2.2
    · exact block2034.2.2
    · exact block2035.2.2


theorem block2019 : Check 15 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
    106175466857809641954 107353994879153387883 108553745688318677281 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([81897931554675282602, 2668797929076178769, 96353200080342106, 18032480483762918, 2352230819769080] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2020.1
    · exact block2036.1
    · exact block2037.1
    · exact block2038.1
    · exact block2039.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([82956279833027207627, 2691430630536098917, 94618474816764815, 17482903454243218, 2248355981203149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2020.2.1
    · exact block2036.2.1
    · exact block2037.2.1
    · exact block2038.2.1
    · exact block2039.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 18 2 start))
      (fun i => ([84030652643812176177, 2714476644852784921, 92934891848494673, 16951793406318284, 2149068269885281] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2020.2.2
    · exact block2036.2.2
    · exact block2037.2.2
    · exact block2038.2.2
    · exact block2039.2.2


theorem block1945 : Check 16 5 (many cos48 48 18 2 start)
    5296927587234847305550 5339072042885830324956 5382847659016476291978 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 18 2 start)
      (fun i => ([4082631601097285362074, 106175466857809641954, 3172202089330139328, 281309602120209639, 38165872866998901, 2974874602602113] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1946.1
    · exact block2019.1
    · exact block2040.1
    · exact block2041.1
    · exact block2042.1
    · exact block2043.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 18 2 start)
      (fun i => ([4114461129327782956414, 107353994879153387883, 3155212398970916392, 272920967959105827, 36728871697162562, 2827551099230091] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1946.2.1
    · exact block2019.2.1
    · exact block2040.2.1
    · exact block2041.2.1
    · exact block2042.2.1
    · exact block2043.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 18 2 start)
      (fun i => ([4147633478742874744264, 108553745688318677281, 3139427134988259033, 264820523294806619, 35349942216162414, 2687523437715342] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1946.2.2
    · exact block2019.2.2
    · exact block2040.2.2
    · exact block2041.2.2
    · exact block2042.2.2
    · exact block2043.2.2


theorem block2048 : Check 12 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
    30625679338695121899 30995341653890198049 31370417401478265855 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([15342009545407113035, 1571448569707067785, 108535136302830481, 3350675552603355, 1021667514230] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2049.1
    · exact block2050.1
    · exact block2051.1
    · exact block2052.1
    · exact block2053.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([15504862929992629665, 1592616857020660307, 110042848822548139, 3390597934861764, 1022629722134] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2049.2.1
    · exact block2050.2.1
    · exact block2051.2.1
    · exact block2052.2.1
    · exact block2053.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([15670178353397391463, 1614088190238236768, 111571876864365041, 3431003248276229, 1023592836246] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2049.2.2
    · exact block2050.2.2
    · exact block2051.2.2
    · exact block2052.2.2
    · exact block2053.2.2


theorem block2047 : Check 13 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
    49630985908007373635 50238313367093451937 50854172334388955591 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([30625679338695121899, 2134804334602195676, 78786533534664603, 973110366465980, 303472245989031] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2048.1
    · exact block2054.1
    · exact block2055.1
    · exact block2056.1
    · exact block2057.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([30995341653890198049, 2161899120280873433, 79663784518972097, 970953307236884, 298588541834738] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2048.2.1
    · exact block2054.2.1
    · exact block2055.2.1
    · exact block2056.2.1
    · exact block2057.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([31370417401478265855, 2189353048486448938, 80551100566532553, 968862391982773, 293783429929264] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2048.2.2
    · exact block2054.2.2
    · exact block2055.2.2
    · exact block2056.2.2
    · exact block2057.2.2


theorem block2046 : Check 14 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
    68668657169127363091 69463977802558524753 70270460816620888335 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([49630985908007373635, 2201775917617568780, 50266380044517282, 6124700550606334, 1317523843226360] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2047.1
    · exact block2058.1
    · exact block2059.1
    · exact block2060.1
    · exact block2061.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([50238313367093451937, 2225858634073178092, 50281357732801120, 5989470860094907, 1273731860586511] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2047.2.1
    · exact block2058.2.1
    · exact block2059.2.1
    · exact block2060.2.1
    · exact block2061.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([50854172334388955591, 2250232352047391563, 50303594634672536, 5857533361883097, 1231395440025017] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2047.2.2
    · exact block2058.2.2
    · exact block2059.2.2
    · exact block2060.2.2
    · exact block2061.2.2


theorem block2045 : Check 15 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
    89254200200435859715 90041745583377001121 90845908277810411495 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([68668657169127363091, 2130215286197938438, 116770037258350476, 21907801765292422, 2518136939701262] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2046.1
    · exact block2062.1
    · exact block2063.1
    · exact block2064.1
    · exact block2065.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([69463977802558524753, 2140159750341963262, 114139065662257114, 21209420877005365, 2403170882776741] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2046.2.1
    · exact block2062.2.1
    · exact block2063.2.1
    · exact block2064.2.1
    · exact block2065.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([70270460816620888335, 2150449546456455420, 111584236514275723, 20535442350006495, 2293453624690913] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2046.2.2
    · exact block2062.2.2
    · exact block2063.2.2
    · exact block2064.2.2
    · exact block2065.2.2


theorem block2044 : Check 16 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
    123205467773572586787 123394637334004587545 123623535211051283367 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([89254200200435859715, 3050765366597450109, 340197185282832387, 41688550331363323, 2898661435345161] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2045.1
    · exact block2066.1
    · exact block2067.1
    · exact block2068.1
    · exact block2069.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([90041745583377001121, 3013897168686834637, 329774478264644294, 40094258065424232, 2756916542991928] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2045.2.1
    · exact block2066.2.1
    · exact block2067.2.1
    · exact block2068.2.1
    · exact block2069.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 18 2 start))
      (fun i => ([90845908277810411495, 2978556118923708333, 319714559320580607, 38564840945964672, 2622102992900071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2045.2.2
    · exact block2066.2.2
    · exact block2067.2.2
    · exact block2068.2.2
    · exact block2069.2.2


theorem block1944 : Check 17 5 (many cos48 48 18 2 start)
    6832057333290204277436 6867994127832872942286 6906251907109075431400 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 18 2 start)
      (fun i => ([5296927587234847305550, 123205467773572586787, 6142612250243275952, 664895243221441021, 51487981312185502, 1872510850310753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1945.1
    · exact block2044.1
    · exact block2070.1
    · exact block2071.1
    · exact block2072.1
    · exact block2073.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 18 2 start)
      (fun i => ([5339072042885830324956, 123394637334004587545, 5988720772662319655, 642612893189380083, 49503694319914293, 1798553117512675] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1945.2.1
    · exact block2044.2.1
    · exact block2070.2.1
    · exact block2071.2.1
    · exact block2072.2.1
    · exact block2073.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 18 2 start)
      (fun i => ([5382847659016476291978, 123623535211051283367, 5840334255354972617, 621154546491601734, 47598519022761325, 1727516460573636] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1945.2.2
    · exact block2044.2.2
    · exact block2070.2.2
    · exact block2071.2.2
    · exact block2072.2.2
    · exact block2073.2.2


theorem block2079 : Check 12 4 (many cos48 48 18 3 start)
    26542823736544719424 26837931044082790500 27136940563295906321 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 3 start)
      (fun i => ([13656673751312293768, 1346966534299001189, 85074905299823378, 2141635989019999, 5476999750944] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2080.1
    · exact block2081.1
    · exact block2082.1
    · exact block2083.1
    · exact block2084.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 3 start)
      (fun i => ([13794464900984821852, 1363416743793781076, 86118222760769795, 2162731414522892, 5465076532026] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2080.2.1
    · exact block2081.2.1
    · exact block2082.2.1
    · exact block2083.2.1
    · exact block2084.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 3 start)
      (fun i => ([13934138525632241249, 1380079562549351883, 87174544513622341, 2184038064800058, 5453179269498] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2080.2.2
    · exact block2081.2.2
    · exact block2082.2.2
    · exact block2083.2.2
    · exact block2084.2.2


theorem block2078 : Check 13 4 (many cos48 48 18 3 start)
    41713371553257604040 42176097387947843364 42644691811152162489 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 3 start)
      (fun i => ([26542823736544719424, 1724879951909363066, 55452905551550221, 1058277446422571, 423349369703282] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2079.1
    · exact block2085.1
    · exact block2086.1
    · exact block2087.1
    · exact block2088.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 3 start)
      (fun i => ([26837931044082790500, 1744350711047756391, 55966131821068669, 1047764399230724, 415314437623157] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2079.2.1
    · exact block2085.2.1
    · exact block2086.2.1
    · exact block2087.2.1
    · exact block2088.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 3 start)
      (fun i => ([27136940563295906321, 1764050878132007429, 56484527006137256, 1037395705893883, 407432004018646] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2079.2.2
    · exact block2085.2.2
    · exact block2086.2.2
    · exact block2087.2.2
    · exact block2088.2.2


theorem block2077 : Check 14 4 (many cos48 48 18 3 start)
    56614903039950440608 57188041950127383740 57768882498003965017 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 3 start)
      (fun i => ([41713371553257604040, 1694366793997574464, 44314548021526989, 8102698428073124, 1485102031078322] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2078.1
    · exact block2089.1
    · exact block2090.1
    · exact block2091.1
    · exact block2092.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 3 start)
      (fun i => ([42176097387947843364, 1709919799052587136, 44017237023021031, 7914015349134798, 1432749377126563] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2078.2.1
    · exact block2089.2.1
    · exact block2090.2.1
    · exact block2091.2.1
    · exact block2092.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 3 start)
      (fun i => ([42644691811152162489, 1725650126920572136, 43729456165699610, 7730213983105478, 1382242253191219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2078.2.2
    · exact block2089.2.2
    · exact block2090.2.2
    · exact block2091.2.2
    · exact block2092.2.2


theorem block2076 : Check 15 4 (many cos48 48 18 3 start)
    74908964799150719656 75371830471372067020 75848628231150092673 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 3 start)
      (fun i => ([56614903039950440608, 1758041403656221896, 141338733887764157, 24888648237301385, 2572760815657487] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2077.1
    · exact block2093.1
    · exact block2094.1
    · exact block2095.1
    · exact block2096.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 3 start)
      (fun i => ([57188041950127383740, 1758153600245667936, 137871547686481032, 24074298632894211, 2454063659448767] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2077.2.1
    · exact block2093.2.1
    · exact block2094.2.1
    · exact block2095.2.1
    · exact block2096.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 3 start)
      (fun i => ([57768882498003965017, 1758613953942719322, 134505597722602787, 23288946019493207, 2340842727382723] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2077.2.2
    · exact block2093.2.2
    · exact block2094.2.2
    · exact block2095.2.2
    · exact block2096.2.2


theorem block2075 : Check 16 4 (many cos48 48 18 3 start)
    110302826523742870152 109998288546471018380 109734671115247598961 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 3 start)
      (fun i => ([74908964799150719656, 3078722316998967333, 389065608268217119, 43232480262110990, 2691826360978081] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2076.1
    · exact block2097.1
    · exact block2098.1
    · exact block2099.1
    · exact block2100.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 3 start)
      (fun i => ([75371830471372067020, 3025511476021786194, 377108121177733824, 41585423280636963, 2564863354916701] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2076.2.1
    · exact block2097.2.1
    · exact block2098.2.1
    · exact block2099.2.1
    · exact block2100.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 3 start)
      (fun i => ([75848628231150092673, 2974152430445019339, 365565577753212309, 40004604851244386, 2443888701277238] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2076.2.2
    · exact block2097.2.2
    · exact block2098.2.2
    · exact block2099.2.2
    · exact block2100.2.2


theorem block2074 : Check 17 4 (many cos48 48 18 3 start)
    182087650044084421640 179736911132851961228 177498606041713421033 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 3 start)
      (fun i => ([110302826523742870152, 6654497277098419439, 706531851051741031, 49029682140818261, 1445690612889180] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2075.1
    · exact block2101.1
    · exact block2102.1
    · exact block2103.1
    · exact block2104.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 3 start)
      (fun i => ([109998288546471018380, 6475711462519489749, 683325168402375619, 47212515886235917, 1395396013028791] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2075.2.1
    · exact block2101.2.1
    · exact block2102.2.1
    · exact block2103.2.1
    · exact block2104.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 3 start)
      (fun i => ([109734671115247598961, 6303076411080452675, 660954510599013958, 45464555168521497, 1346851128323611] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2075.2.2
    · exact block2101.2.2
    · exact block2102.2.2
    · exact block2103.2.2
    · exact block2104.2.2


theorem block7 : Check 18 7 start
    291787355706911162881789236 511647312078138742736018834 1534879510860615608148137240 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 7 start
      (fun i => ([279964075294377905571108922, 799352108490001230379203, 6832057333290204277436, 182087650044084421640, 12221397469297001256, 913241108137196647, 35376088623980740, 51322978342078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block8.1
    · exact block1482.1
    · exact block1944.1
    · exact block2074.1
    · exact block2105.1
    · exact block2106.1
    · exact block2107.1
    · exact block2108.1
  · refine merge cos48 48 (charge 2240 4 2) 17 7 start
      (fun i => ([498993425692034897239575146, 858528362433150206854736, 6867994127832872942286, 179736911132851961228, 11859982904750541535, 884680422972121280, 34303544703232875, 50981703961670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block8.2.1
    · exact block1482.2.1
    · exact block1944.2.1
    · exact block2074.2.1
    · exact block2105.2.1
    · exact block2106.2.1
    · exact block2107.2.1
    · exact block2108.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 7 start
      (fun i => ([1521208690660702719781956096, 930997034038452190457200, 6906251907109075431400, 177498606041713421033, 11510875424176762040, 857075048793883022, 33264136432299787, 50642698900123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block8.2.2
    · exact block1482.2.2
    · exact block1944.2.2
    · exact block2074.2.2
    · exact block2105.2.2
    · exact block2106.2.2
    · exact block2107.2.2
    · exact block2108.2.2


theorem block2119 : Check 8 6 (many cos48 48 19 1 start)
    252444320932728735805633 297777469979769220222028 353074587320103319740097 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 7 6 (many cos48 48 19 1 start)
      (fun i => ([205226718445844466601801, 3681265008802995877157, 44913676476587124021, 1767494256191730992, 251125090743393387, 23116021810567067, 1475214005796691] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2120.1
    · exact block2121.1
    · exact block2122.1
    · exact block2123.1
    · exact block2124.1
    · exact block2125.1
    · exact block2126.1
  · refine merge cos48 48 (charge 2240 4 2) 7 6 (many cos48 48 19 1 start)
      (fun i => ([245682640184303285813192, 4079408237721083296178, 46730754764867403793, 1721202063807689875, 243015307131381835, 22284149296365897, 1423380237911789] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2120.2.1
    · exact block2121.2.1
    · exact block2122.2.1
    · exact block2123.2.1
    · exact block2124.2.1
    · exact block2125.2.1
    · exact block2126.2.1
  · refine merge cos48 48 (charge 2240 4 3) 7 6 (many cos48 48 19 1 start)
      (fun i => ([295488403264643172953637, 4528068347159579214996, 48674925415618546369, 1676338195952541834, 235174015201328153, 21482260796961454, 1373367724083985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2120.2.2
    · exact block2121.2.2
    · exact block2122.2.2
    · exact block2123.2.2
    · exact block2124.2.2
    · exact block2125.2.2
    · exact block2126.2.2


theorem block2118 : Check 9 6 (many cos48 48 19 1 start)
    291494746604605961870933 339600269890631337996828 397988732982139251421149 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 6 (many cos48 48 19 1 start)
      (fun i => ([252444320932728735805633, 2935518500766313416555, 50694745753544239820, 4404765491958080822, 313065183581950800, 13554692458056125, 285839748480905] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2119.1
    · exact block2127.1
    · exact block2128.1
    · exact block2129.1
    · exact block2130.1
    · exact block2131.1
    · exact block2132.1
  · refine merge cos48 48 (charge 2240 4 2) 8 6 (many cos48 48 19 1 start)
      (fun i => ([297777469979769220222028, 3171949868303310745006, 50005028363250684742, 4273100138799654860, 303549752617581720, 13196972039825680, 281374367762957] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2119.2.1
    · exact block2127.2.1
    · exact block2128.2.1
    · exact block2129.2.1
    · exact block2130.2.1
    · exact block2131.2.1
    · exact block2132.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 6 (many cos48 48 19 1 start)
      (fun i => ([353074587320103319740097, 3434649502458530425422, 49365899679227604423, 4145468949454342315, 294324703052896265, 12848773410593867, 276978745100221] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2119.2.2
    · exact block2127.2.2
    · exact block2128.2.2
    · exact block2129.2.2
    · exact block2130.2.2
    · exact block2131.2.2
    · exact block2132.2.2


theorem block2133 : Check 9 5 (many cos48 48 10 1 (many cos48 48 19 1 start))
    2768368447011139883739 2886491181549683801759 3018593768848751327064 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 10 1 (many cos48 48 19 1 start))
      (fun i => ([2086836045354235948565, 48653585123701803607, 4306858506738561408, 273657364856527463, 10309939397387169, 150806563446007] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2134.1
    · exact block2135.1
    · exact block2136.1
    · exact block2137.1
    · exact block2138.1
    · exact block2139.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 10 1 (many cos48 48 19 1 start))
      (fun i => ([2220495417438837340831, 47661049444420872672, 4182642839930787492, 265865324142166932, 10069490058856938, 149091666385154] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2134.2.1
    · exact block2135.2.1
    · exact block2136.2.1
    · exact block2137.2.1
    · exact block2138.2.1
    · exact block2139.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 10 1 (many cos48 48 19 1 start))
      (fun i => ([2367567509933779748088, 46708784253048244260, 4062080826477553147, 258296109533352789, 9834723525873329, 147396270278783] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2134.2.2
    · exact block2135.2.2
    · exact block2136.2.2
    · exact block2137.2.2
    · exact block2138.2.2
    · exact block2139.2.2


theorem block2117 : Check 10 6 (many cos48 48 19 1 start)
    330735219994023607165461 380106028394277908187936 439931977382988161757761 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 6 (many cos48 48 19 1 start)
      (fun i => ([291494746604605961870933, 2768368447011139883739, 86463921576056882801, 4960791974093346936, 159063292886558968, 1602381683313584, 111988900747678] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2118.1
    · exact block2133.1
    · exact block2140.1
    · exact block2141.1
    · exact block2142.1
    · exact block2143.1
    · exact block2144.1
  · refine merge cos48 48 (charge 2240 4 2) 9 6 (many cos48 48 19 1 start)
      (fun i => ([339600269890631337996828, 2886491181549683801759, 84279366248659559540, 4833858814029555065, 155721101282366608, 1586652609434793, 113098082542516] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2118.2.1
    · exact block2133.2.1
    · exact block2140.2.1
    · exact block2141.2.1
    · exact block2142.2.1
    · exact block2143.2.1
    · exact block2144.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 6 (many cos48 48 19 1 start)
      (fun i => ([397988732982139251421149, 3018593768848751327064, 82159779682089674599, 4710220158565634455, 152450860413395728, 1571103649951081, 114218250106888] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2118.2.2
    · exact block2133.2.2
    · exact block2140.2.2
    · exact block2141.2.2
    · exact block2142.2.2
    · exact block2143.2.2
    · exact block2144.2.2


theorem block2146 : Check 9 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
    2176347194366949461323 2236833833227521531842 2304858491274148455592 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
      (fun i => ([1536653870270408794373, 46292970853152886031, 3953860707623911584, 225366087703169768, 7226126282802121, 56566911799755] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2147.1
    · exact block2148.1
    · exact block2149.1
    · exact block2150.1
    · exact block2151.1
    · exact block2152.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
      (fun i => ([1612472026457557181646, 45238046723030658882, 3846306548963097978, 219508858196925490, 7082142733797357, 56172083625453] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2147.2.1
    · exact block2148.2.1
    · exact block2149.2.1
    · exact block2150.2.1
    · exact block2151.2.1
    · exact block2152.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
      (fun i => ([1695360942429362100772, 44216710139892031066, 3741724830041604694, 213804782133841322, 6941083914165925, 55780011289895] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2147.2.2
    · exact block2148.2.2
    · exact block2149.2.2
    · exact block2150.2.2
    · exact block2151.2.2
    · exact block2152.2.2


theorem block2145 : Check 10 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
    3145850770586788361965 3182711685131015990036 3227733631384619876672 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
      (fun i => ([2176347194366949461323, 79428509439275781833, 4153843098166122859, 112314589878772048, 907990011139067, 217234663852461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2146.1
    · exact block2153.1
    · exact block2154.1
    · exact block2155.1
    · exact block2156.1
    · exact block2157.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
      (fun i => ([2236833833227521531842, 77473503993294925061, 4056069453677940348, 110256031384411199, 906296566439735, 220237104984967] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2146.2.1
    · exact block2153.2.1
    · exact block2154.2.1
    · exact block2155.2.1
    · exact block2156.2.1
    · exact block2157.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 11 1 (many cos48 48 19 1 start))
      (fun i => ([2304858491274148455592, 75571140916127430400, 3960632343152435721, 108236492552562260, 904660318815495, 223281043420870] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2146.2.2
    · exact block2153.2.2
    · exact block2154.2.2
    · exact block2155.2.2
    · exact block2156.2.2
    · exact block2157.2.2


theorem block2116 : Check 11 6 (many cos48 48 19 1 start)
    374986897412304779780217 424654538189586790660048 484878694814143590979465 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 6 (many cos48 48 19 1 start)
      (fun i => ([330735219994023607165461, 3145850770586788361965, 100360053942756059986, 2926677000531009056, 43344800791803575, 5898184080814060, 959547747469774] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2117.1
    · exact block2145.1
    · exact block2158.1
    · exact block2159.1
    · exact block2160.1
    · exact block2161.1
    · exact block2162.1
  · refine merge cos48 48 (charge 2240 4 2) 10 6 (many cos48 48 19 1 start)
      (fun i => ([380106028394277908187936, 3182711685131015990036, 98077554117259705016, 2873039243277652117, 43380516627671228, 6018309021096167, 987632093631144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2117.2.1
    · exact block2145.2.1
    · exact block2158.2.1
    · exact block2159.2.1
    · exact block2160.2.1
    · exact block2161.2.1
    · exact block2162.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 6 (many cos48 48 19 1 start)
      (fun i => ([439931977382988161757761, 3227733631384619876672, 95849585036261267750, 2820454383051762068, 43424585989885298, 6141104059882005, 1016538421295145] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2117.2.2
    · exact block2145.2.2
    · exact block2158.2.2
    · exact block2159.2.2
    · exact block2160.2.2
    · exact block2161.2.2
    · exact block2162.2.2


theorem block2165 : Check 9 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
    1753490663225953629697 1783815204047817874124 1818424773143847975303 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([1175125760751464469263, 42644351284002695521, 3436914848194680409, 175905952065573094, 4650512846831162, 8703552582762] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2166.1
    · exact block2167.1
    · exact block2168.1
    · exact block2169.1
    · exact block2170.1
    · exact block2171.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([1218979592957302182256, 41670204258740666726, 3350529850638770420, 171827388125085437, 4573820974840739, 8679673878554] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2166.2.1
    · exact block2167.2.1
    · exact block2168.2.1
    · exact block2169.2.1
    · exact block2170.2.1
    · exact block2171.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([1266752906684059393417, 40723036646373849015, 3266345219602779035, 167844251474659255, 4498426330302589, 8655860686963] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2166.2.2
    · exact block2167.2.2
    · exact block2168.2.2
    · exact block2169.2.2
    · exact block2170.2.2
    · exact block2171.2.2


theorem block2164 : Check 10 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
    2587385062334118202787 2598747224550769085908 2614850282833590043789 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([1753490663225953629697, 69618320638825422929, 3292823864349391733, 73970100420977822, 873105860143391, 336926357655545] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2165.1
    · exact block2172.1
    · exact block2173.1
    · exact block2174.1
    · exact block2175.1
    · exact block2176.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([1783815204047817874124, 68010428969763118496, 3222996283371107403, 72830619155057551, 880780011622038, 342735535667612] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2165.2.1
    · exact block2172.2.1
    · exact block2173.2.1
    · exact block2174.2.1
    · exact block2175.2.1
    · exact block2176.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([1818424773143847975303, 66441946745864366091, 3154675448173272543, 71709790363113062, 888555489502724, 348644873695093] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2165.2.2
    · exact block2172.2.2
    · exact block2173.2.2
    · exact block2174.2.2
    · exact block2175.2.2
    · exact block2176.2.2


theorem block2163 : Check 11 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
    3507706198899969368317 3500458462294414697874 3498354750273636505109 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([2587385062334118202787, 83090750709378111269, 2134215322792625095, 42210162996396044, 7924194035423901, 1070874931857920] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2164.1
    · exact block2177.1
    · exact block2178.1
    · exact block2179.1
    · exact block2180.1
    · exact block2181.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([2598747224550769085908, 81356958930515801191, 2101183200006209559, 42639429493817355, 8097970821685739, 1104012906217818] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2164.2.1
    · exact block2177.2.1
    · exact block2178.2.1
    · exact block2179.2.1
    · exact block2180.2.1
    · exact block2181.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 12 1 (many cos48 48 19 1 start))
      (fun i => ([2614850282833590043789, 79660954133179475940, 2068751591843825672, 43079642228824883, 8275867671430349, 1138176327445515] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2164.2.2
    · exact block2177.2.2
    · exact block2178.2.2
    · exact block2179.2.2
    · exact block2180.2.2
    · exact block2181.2.2


theorem block2115 : Check 12 6 (many cos48 48 19 1 start)
    422241475014948189496005 471740667833897661516292 531859912394093970066565 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 6 (many cos48 48 19 1 start)
      (fun i => ([374986897412304779780217, 3507706198899969368317, 80875828802333203792, 1684172410465500321, 152252300473252211, 18068981788092496, 1189147068917613] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2116.1
    · exact block2163.1
    · exact block2182.1
    · exact block2183.1
    · exact block2184.1
    · exact block2185.1
    · exact block2186.1
  · refine merge cos48 48 (charge 2240 4 2) 11 6 (many cos48 48 19 1 start)
      (fun i => ([424654538189586790660048, 3500458462294414697874, 79491208093278138469, 1688364234879807349, 155719869743296963, 18572790128391237, 1227955584290768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2116.2.1
    · exact block2163.2.1
    · exact block2182.2.1
    · exact block2183.2.1
    · exact block2184.2.1
    · exact block2185.2.1
    · exact block2186.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 6 (many cos48 48 19 1 start)
      (fun i => ([484878694814143590979465, 3498354750273636505109, 78135040265677356276, 1693036224949415623, 159273852449371893, 19091073882729967, 1268030638433462] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2116.2.2
    · exact block2163.2.2
    · exact block2182.2.2
    · exact block2183.2.2
    · exact block2184.2.2
    · exact block2185.2.2
    · exact block2186.2.2


theorem block2190 : Check 9 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
    1432348284070428130302 1447634174791736025171 1465496645508336302282 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([928502013816066159160, 37868255917606360543, 2860866765648265184, 131362757755106217, 2749716556569344, 1328357303546] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2191.1
    · exact block2192.1
    · exact block2193.1
    · exact block2194.1
    · exact block2195.1
    · exact block2196.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([954861835088648727081, 37043884211499505549, 2795522561045422953, 128693690696454327, 2713216718421401, 1329783914570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2191.2.1
    · exact block2192.2.1
    · exact block2193.2.1
    · exact block2194.2.1
    · exact block2195.2.1
    · exact block2196.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([983528976631969950188, 36239952600402565711, 2731688943881591315, 126079566058241133, 2677215420398806, 1331212057727] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2191.2.2
    · exact block2192.2.2
    · exact block2193.2.2
    · exact block2194.2.2
    · exact block2195.2.2
    · exact block2196.2.2


theorem block2189 : Check 10 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
    2122065075485075300324 2123019151626061161175 2126861877468501415008 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([1432348284070428130302, 58589678833493271491, 2499186801692115833, 46639736751348212, 1336822152893028, 450196865328831] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2190.1
    · exact block2197.1
    · exact block2198.1
    · exact block2199.1
    · exact block2200.1
    · exact block2201.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([1447634174791736025171, 57348650897567540266, 2452232753794398962, 46076282668927008, 1354516114083679, 459181382278747] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2190.2.1
    · exact block2197.2.1
    · exact block2198.2.1
    · exact block2199.2.1
    · exact block2200.2.1
    · exact block2201.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([1465496645508336302282, 56135157538666488035, 2406179893447359281, 45520959086583476, 1372463277690479, 468345201998273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2190.2.2
    · exact block2197.2.2
    · exact block2198.2.2
    · exact block2199.2.2
    · exact block2200.2.2
    · exact block2201.2.2


theorem block2188 : Check 11 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
    2849253134450202233032 2837144559557684587761 2828184311918093329392 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([2122065075485075300324, 66143630950232371310, 1525027163594539365, 49241876014424359, 9691229580474342, 1125452232179654] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2189.1
    · exact block2202.1
    · exact block2203.1
    · exact block2204.1
    · exact block2205.1
    · exact block2206.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([2123019151626061161175, 64902000205672973781, 1506842755004916045, 50016547527442783, 9915180713966009, 1161169230760738] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2189.2.1
    · exact block2202.2.1
    · exact block2203.2.1
    · exact block2204.2.1
    · exact block2205.2.1
    · exact block2206.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([2126861877468501415008, 63684832152551671876, 1488989975160723497, 50807559651859594, 10144656425601996, 1198019732791517] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2189.2.2
    · exact block2202.2.2
    · exact block2203.2.2
    · exact block2204.2.2
    · exact block2205.2.2
    · exact block2206.2.2


theorem block2187 : Check 12 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
    3556737687726096636068 3536677711396681178517 3519977182622179835952 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([2849253134450202233032, 62856623069467666150, 1576308907587008310, 179235785892480721, 18654715841134784, 1085191845255273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2188.1
    · exact block2207.1
    · exact block2208.1
    · exact block2209.1
    · exact block2210.1
    · exact block2211.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([2837144559557684587761, 61964000426822261662, 1591343728956911539, 183369614493882209, 19175265655148085, 1119000017971533] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2188.2.1
    · exact block2207.2.1
    · exact block2208.2.1
    · exact block2209.2.1
    · exact block2210.2.1
    · exact block2211.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 13 1 (many cos48 48 19 1 start))
      (fun i => ([2828184311918093329392, 61089461193952444412, 1606898335311885333, 187606858260576899, 19710664058985427, 1153861453801970] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2188.2.2
    · exact block2207.2.2
    · exact block2208.2.2
    · exact block2209.2.2
    · exact block2210.2.2
    · exact block2211.2.2


theorem block2212 : Check 12 4 (many cos48 48 13 2 (many cos48 48 19 1 start))
    67265332150861225381 67070179565666128616 66895009471392010121 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 2 (many cos48 48 19 1 start))
      (fun i => ([48697152011673826693, 1630497739606122004, 204583541977079310, 18714688422970731, 957699084590989] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2213.1
    · exact block2214.1
    · exact block2215.1
    · exact block2216.1
    · exact block2217.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 2 (many cos48 48 19 1 start))
      (fun i => ([48177777707730828328, 1654672189781874917, 209326774204146119, 19231579002035342, 985701919728947] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2213.2.1
    · exact block2214.2.1
    · exact block2215.2.1
    · exact block2216.2.1
    · exact block2217.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 2 (many cos48 48 19 1 start))
      (fun i => ([47670109205572405033, 1679466746338537104, 214188290327304878, 19762967202049228, 1014523549400993] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2213.2.2
    · exact block2214.2.2
    · exact block2215.2.2
    · exact block2216.2.2
    · exact block2217.2.2


theorem block2114 : Check 13 6 (many cos48 48 19 1 start)
    469579226048520905006337 518839037716783419429424 578760730747436966147425 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 6 (many cos48 48 19 1 start)
      (fun i => ([422241475014948189496005, 3556737687726096636068, 67265332150861225381, 3389396887980216716, 314257613011572834, 16828146091613971, 351852479379961] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2115.1
    · exact block2187.1
    · exact block2212.1
    · exact block2218.1
    · exact block2219.1
    · exact block2220.1
    · exact block2221.1
  · refine merge cos48 48 (charge 2240 4 2) 12 6 (many cos48 48 19 1 start)
      (fun i => ([471740667833897661516292, 3536677711396681178517, 67070179565666128616, 3459271000537723868, 321706867444780507, 17242961016009568, 358053089985568] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2115.2.1
    · exact block2187.2.1
    · exact block2212.2.1
    · exact block2218.2.1
    · exact block2219.2.1
    · exact block2220.2.1
    · exact block2221.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 6 (many cos48 48 19 1 start)
      (fun i => ([531859912394093970066565, 3519977182622179835952, 66895009471392010121, 3530839314352258513, 329340491436989298, 17668052717928731, 364362972442691] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2115.2.2
    · exact block2187.2.2
    · exact block2212.2.2
    · exact block2218.2.2
    · exact block2219.2.2
    · exact block2220.2.2
    · exact block2221.2.2


theorem block2226 : Check 9 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
    1179180241994737727535 1187336264496770004995 1197127027278843818319 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([752672219981700266737, 32631019121642028675, 2311665077041888234, 95119971511353268, 1511956923462735, 21045004886389] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2227.1
    · exact block2228.1
    · exact block2229.1
    · exact block2230.1
    · exact block2231.1
    · exact block2232.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([769457511809674043355, 31971420783273802904, 2264214026340923173, 93445086900790098, 1496256564057913, 21135110411400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2227.2.1
    · exact block2228.2.1
    · exact block2229.2.1
    · exact block2230.2.1
    · exact block2231.2.1
    · exact block2232.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([787688253737796002861, 31326567781980525021, 2217748535590683904, 91800214334765285, 1480724144733253, 21225601728939] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2227.2.2
    · exact block2228.2.2
    · exact block2229.2.2
    · exact block2230.2.2
    · exact block2231.2.2
    · exact block2232.2.2


theorem block2225 : Check 10 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
    1734488949876343893005 1732234677886629252417 1731819388759606664627 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([1179180241994737727535, 47895839740862264719, 1844614197966484005, 29809956802743036, 2046251858178202, 538933170326845] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2226.1
    · exact block2233.1
    · exact block2234.1
    · exact block2235.1
    · exact block2236.1
    · exact block2237.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([1187336264496770004995, 46977774097015916215, 1814272853738336071, 29575615079799586, 2076078550219314, 550711867660326] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2226.2.1
    · exact block2233.2.1
    · exact block2234.2.1
    · exact block2235.2.1
    · exact block2236.2.1
    · exact block2237.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([1197127027278843818319, 46078044555441654814, 1784445162014213097, 29344889568196958, 2106379305920199, 562747995262554] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2226.2.2
    · exact block2233.2.2
    · exact block2234.2.2
    · exact block2235.2.2
    · exact block2236.2.2
    · exact block2237.2.2


theorem block2224 : Check 11 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
    2298358849706914054973 2287329023166761068629 2278300184251185930003 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([1734488949876343893005, 51374016721646904444, 1110554924619478951, 59985114832354398, 10911672039297300, 1118521237181989] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2225.1
    · exact block2238.1
    · exact block2239.1
    · exact block2240.1
    · exact block2241.1
    · exact block2242.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([1732234677886629252417, 50519324460379291906, 1102148539670626436, 61057116698104332, 11170809080893758, 1153907099812266] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2225.2.1
    · exact block2238.2.1
    · exact block2239.2.1
    · exact block2240.2.1
    · exact block2241.2.1
    · exact block2242.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([1731819388759606664627, 49679812627166351908, 1093938846462501321, 62151337364794951, 11436439676954314, 1190412439867258] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2225.2.2
    · exact block2238.2.2
    · exact block2239.2.2
    · exact block2240.2.2
    · exact block2241.2.2
    · exact block2242.2.2


theorem block2223 : Check 12 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
    2865460184106000428367 2850430234172935229439 2837550382127834741991 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([2298358849706914054973, 48663725157551089849, 1580506180067704225, 196998730553481467, 18175458406035944, 934390753309782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2224.1
    · exact block2243.1
    · exact block2244.1
    · exact block2245.1
    · exact block2246.1
    · exact block2247.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([2287329023166761068629, 48133627993743957645, 1603009370024265589, 201501990387935121, 18670413846980611, 961372780334445] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2224.2.1
    · exact block2243.2.1
    · exact block2244.2.1
    · exact block2245.2.1
    · exact block2246.2.1
    · exact block2247.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([2278300184251185930003, 47615127415545777230, 1626091589733228751, 206116035968579151, 19179062097081772, 989133956531744] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2224.2.2
    · exact block2243.2.2
    · exact block2244.2.2
    · exact block2245.2.2
    · exact block2246.2.2
    · exact block2247.2.2


theorem block2248 : Check 12 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 19 1 start)))
    57841589035805328793 57966611823142858274 58108585117160506249 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 19 1 start)))
      (fun i => ([38104767557549890417, 1740160421679190442, 218151566797641659, 17725469938819245, 792841477268699] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2249.1
    · exact block2250.1
    · exact block2251.1
    · exact block2252.1
    · exact block2253.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 19 1 start)))
      (fun i => ([37851859258312701634, 1770522731503002511, 223134262389016823, 18197684443046236, 813907080765828] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2249.2.1
    · exact block2250.2.1
    · exact block2251.2.1
    · exact block2252.2.1
    · exact block2253.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 19 1 start)))
      (fun i => ([37606972688948681881, 1801585215022112315, 228238276761058381, 18682610859208334, 835532392178626] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2249.2.2
    · exact block2250.2.2
    · exact block2251.2.2
    · exact block2252.2.2
    · exact block2253.2.2


theorem block2222 : Check 13 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
    3613302234576437135305 3603095717685416030819 3595291795787685497305 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([2865460184106000428367, 57841589035805328793, 3592528773855670776, 307188745446554608, 14289465613005084, 211008543494144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2223.1
    · exact block2248.1
    · exact block2254.1
    · exact block2255.1
    · exact block2256.1
    · exact block2257.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([2850430234172935229439, 57966611823142858274, 3667210534164059574, 314186708274929322, 14614537635928284, 213882550663350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2223.2.1
    · exact block2248.2.1
    · exact block2254.2.1
    · exact block2255.2.1
    · exact block2256.2.1
    · exact block2257.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 14 1 (many cos48 48 19 1 start))
      (fun i => ([2837550382127834741991, 58108585117160506249, 3743621792078493889, 321349868960608661, 14947047822105710, 216795702774612] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2223.2.2
    · exact block2248.2.2
    · exact block2254.2.2
    · exact block2255.2.2
    · exact block2256.2.2
    · exact block2257.2.2


theorem block2259 : Check 12 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
    51826709406842316163 52183220030345942535 52555271238662968561 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
      (fun i => ([30653339351779144947, 1902475139698825988, 225915773036057874, 16299688588216153, 625021861516090] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2260.1
    · exact block2261.1
    · exact block2262.1
    · exact block2263.1
    · exact block2264.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
      (fun i => ([30592485002931805471, 1937817297316788850, 230964078126288643, 16713214210365327, 639744944825523] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2260.2.1
    · exact block2261.2.1
    · exact block2262.2.1
    · exact block2263.2.1
    · exact block2264.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
      (fun i => ([30537787773940258481, 1973932126774365945, 236131490563326357, 17137301233150832, 654814846695208] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2260.2.2
    · exact block2261.2.2
    · exact block2262.2.2
    · exact block2263.2.2
    · exact block2264.2.2


theorem block2258 : Check 13 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
    89341722810574747979 90474050558423484167 91639135361641921065 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
      (fun i => ([51826709406842316163, 3766730434682885510, 291981256305445733, 11625272706829576, 100690520006482] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2259.1
    · exact block2265.1
    · exact block2266.1
    · exact block2267.1
    · exact block2268.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
      (fun i => ([52183220030345942535, 3843728968343189221, 298319830269148327, 11865521258340212, 101635912848827] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2259.2.1
    · exact block2265.2.1
    · exact block2266.2.1
    · exact block2267.2.1
    · exact block2268.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 2 (many cos48 48 19 1 start))
      (fun i => ([52555271238662968561, 3922434638702758580, 304800028975899933, 12110777344440554, 102590182074234] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2259.2.2
    · exact block2265.2.2
    · exact block2266.2.2
    · exact block2267.2.2
    · exact block2268.2.2


theorem block2113 : Check 14 6 (many cos48 48 19 1 start)
    519260915984924117792417 568485309583834343721160 628402781525838015488137 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 6 (many cos48 48 19 1 start)
      (fun i => ([469579226048520905006337, 3613302234576437135305, 89341722810574747979, 5604647592318571989, 266530192183785612, 4389041366924459, 96812718011288] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2114.1
    · exact block2222.1
    · exact block2258.1
    · exact block2269.1
    · exact block2270.1
    · exact block2271.1
    · exact block2272.1
  · refine merge cos48 48 (charge 2240 4 2) 13 6 (many cos48 48 19 1 start)
      (fun i => ([518839037716783419429424, 3603095717685416030819, 90474050558423484167, 5716543157443114775, 271554333454086549, 4448628143262897, 95929642769686] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2114.2.1
    · exact block2222.2.1
    · exact block2258.2.1
    · exact block2269.2.1
    · exact block2270.2.1
    · exact block2271.2.1
    · exact block2272.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 6 (many cos48 48 19 1 start)
      (fun i => ([578760730747436966147425, 3595291795787685497305, 91639135361641921065, 5830795257771458756, 276675185267093410, 4509052327778686, 95054622480970] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2114.2.2
    · exact block2222.2.2
    · exact block2258.2.2
    · exact block2269.2.2
    · exact block2270.2.2
    · exact block2271.2.2
    · exact block2272.2.2


theorem block2278 : Check 9 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
    978313425236542597764 983227295740513982646 989232324954681522766 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([623044012789384477206, 27612007747885923735, 1841176518598641559, 67950849528184827, 806505179242430, 52682742470009] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2279.1
    · exact block2280.1
    · exact block2281.1
    · exact block2282.1
    · exact block2283.1
    · exact block2284.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([634513008440460278600, 27100056711406163991, 1807365101306928087, 66917355516078804, 800380126013385, 53040073361423] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2279.2.1
    · exact block2280.2.1
    · exact block2281.2.1
    · exact block2282.2.1
    · exact block2283.2.1
    · exact block2284.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([646943232567700229780, 26598455457517803369, 1774182253236073850, 65899930186767941, 794305911568384, 53399827918728] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2279.2.2
    · exact block2280.2.2
    · exact block2281.2.2
    · exact block2282.2.2
    · exact block2283.2.2
    · exact block2284.2.2


theorem block2277 : Check 10 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
    1420133293478170897248 1417617633633475552430 1416324417548782925574 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([978313425236542597764, 38590818524838338422, 1349804220687925310, 21000731590117764, 2756035146397205, 592900837709542] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2278.1
    · exact block2285.1
    · exact block2286.1
    · exact block2287.1
    · exact block2288.1
    · exact block2289.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([983227295740513982646, 37925105582841961892, 1330505321694241598, 20947614697413349, 2798150446672755, 606499538918707] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2278.2.1
    · exact block2285.2.1
    · exact block2286.2.1
    · exact block2287.2.1
    · exact block2288.2.1
    · exact block2289.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([989232324954681522766, 37271343864873645588, 1311494849026953968, 20896613385544030, 2840972362729565, 620410138278144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2278.2.2
    · exact block2285.2.2
    · exact block2286.2.2
    · exact block2287.2.2
    · exact block2288.2.2
    · exact block2289.2.2


theorem block2276 : Check 11 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
    1857152821081141822814 1848888961000038482076 1841948982916010431234 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([1420133293478170897248, 39621977674055900647, 855967139162999705, 70135212624206984, 11454955147654543, 1057871066969023] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2277.1
    · exact block2290.1
    · exact block2291.1
    · exact block2292.1
    · exact block2293.1
    · exact block2294.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([1417617633633475552430, 39044023436404186711, 853598681671599777, 71425483836621803, 11727676156640911, 1090404256126698] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2277.2.1
    · exact block2290.2.1
    · exact block2291.2.1
    · exact block2292.2.1
    · exact block2293.2.1
    · exact block2294.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([1416324417548782925574, 38475387288819731490, 851369151927568249, 72742321218446499, 12007183624358989, 1123937953219430] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2277.2.2
    · exact block2290.2.2
    · exact block2291.2.2
    · exact block2292.2.2
    · exact block2293.2.2
    · exact block2294.2.2


theorem block2275 : Check 12 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
    2322665730762060822480 2313009439000261078474 2304789541710844054116 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([1857152821081141822814, 38313536464754660769, 1619220585293716245, 203002593420772306, 16802323078401950, 760259427806303] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2276.1
    · exact block2295.1
    · exact block2296.1
    · exact block2297.1
    · exact block2298.1
    · exact block2299.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([1848888961000038482076, 38027779524214075263, 1645935063002865653, 207515493098974555, 17238496061363770, 780034535629739] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2276.2.1
    · exact block2295.2.1
    · exact block2296.2.1
    · exact block2297.2.1
    · exact block2298.2.1
    · exact block2299.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([1841948982916010431234, 37749885346838210101, 1673259132104872296, 212135502790595841, 17686118132100520, 800324013778786] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2276.2.2
    · exact block2295.2.2
    · exact block2296.2.2
    · exact block2297.2.2
    · exact block2298.2.2
    · exact block2299.2.2


theorem block2300 : Check 12 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
    51134563642251708398 51449794936317379890 51779858056771955040 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([30733244462992482486, 1829636981098672088, 218533864149381229, 15923962965785340, 615235998723052] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2301.1
    · exact block2302.1
    · exact block2303.1
    · exact block2304.1
    · exact block2305.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([30652992333784407690, 1862979908264682626, 223355865913826767, 16323398153464465, 629613348300369] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2301.2.1
    · exact block2302.2.1
    · exact block2303.2.1
    · exact block2304.2.1
    · exact block2305.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([30578765365923169184, 1897045310745770113, 228290310749878585, 16732922500267125, 644326679811932] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2301.2.2
    · exact block2302.2.2
    · exact block2303.2.2
    · exact block2304.2.2
    · exact block2305.2.2


theorem block2274 : Check 13 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
    3002947983596932872492 2999880882547112069878 2998473911835039688756 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([2322665730762060822480, 51134563642251708398, 3632992955587341048, 283780956424779984, 11390347158934643, 99809442629811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2275.1
    · exact block2300.1
    · exact block2306.1
    · exact block2307.1
    · exact block2308.1
    · exact block2309.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([2313009439000261078474, 51449794936317379890, 3706277473480502311, 289866381236841016, 11623262344967592, 100742434762857] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2275.2.1
    · exact block2300.2.1
    · exact block2306.2.1
    · exact block2307.2.1
    · exact block2308.2.1
    · exact block2309.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([2304789541710844054116, 51779858056771955040, 3781169024291289834, 296086202894823848, 11860980756178966, 101684148258305] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2275.2.2
    · exact block2300.2.2
    · exact block2306.2.2
    · exact block2307.2.2
    · exact block2308.2.2
    · exact block2309.2.2


theorem block2311 : Check 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
    47446247826906139373 47923966677457613401 48415816783787797480 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([25708391652888661925, 1999392706304191143, 220059684401855346, 14187332856282515, 455465408648720] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2312.1
    · exact block2313.1
    · exact block2314.1
    · exact block2315.1
    · exact block2316.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([25766068284281141537, 2036406594633184803, 224771746948682160, 14521561602684938, 464608628543974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2312.2.1
    · exact block2313.2.1
    · exact block2314.2.1
    · exact block2315.2.1
    · exact block2316.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([25828922604904154400, 2074190849788614752, 229589418986658193, 14863698706168274, 473935393596479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2312.2.2
    · exact block2313.2.2
    · exact block2314.2.2
    · exact block2315.2.2
    · exact block2316.2.2


theorem block2310 : Check 13 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
    83959344853480491869 85154540293086751913 86378837788497727384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([47446247826906139373, 3742993575415506778, 261960826602950138, 8801155357454310, 28225833809815] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2311.1
    · exact block2317.1
    · exact block2318.1
    · exact block2319.1
    · exact block2320.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([47923966677457613401, 3816129818703427632, 267262635788187050, 8961811051817864, 28365839191038] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2311.2.1
    · exact block2317.2.1
    · exact block2318.2.1
    · exact block2319.2.1
    · exact block2320.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 19 1 start)))
      (fun i => ([48415816783787797480, 3890795898315555645, 272674322698621919, 9125436524817474, 28506539024970] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2311.2.2
    · exact block2317.2.2
    · exact block2318.2.2
    · exact block2319.2.2
    · exact block2320.2.2


theorem block2273 : Check 14 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
    4070428834995406614494 4083549746842302014808 4098704369528368189844 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([3002947983596932872492, 83959344853480491869, 5254015606876691636, 218700481759813250, 2795032009455749, 223046470613686] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2274.1
    · exact block2310.1
    · exact block2321.1
    · exact block2322.1
    · exact block2323.1
    · exact block2324.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([2999880882547112069878, 85154540293086751913, 5352369302672043909, 222449075206756245, 2821554248757017, 219965656237765] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2274.2.1
    · exact block2310.2.1
    · exact block2321.2.1
    · exact block2322.2.1
    · exact block2323.2.1
    · exact block2324.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 15 1 (many cos48 48 19 1 start))
      (fun i => ([2998473911835039688756, 86378837788497727384, 5452655089747850838, 226263268080771896, 2848413691531732, 216927395403234] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2274.2.2
    · exact block2310.2.2
    · exact block2321.2.2
    · exact block2322.2.2
    · exact block2323.2.2
    · exact block2324.2.2


theorem block2327 : Check 12 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
    44457525727081312075 45003287620641585122 45561966649748078317 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([22494690822062472051, 2071767738150792376, 208437188470549651, 11916625279022144, 304279224412549] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2328.1
    · exact block2329.1
    · exact block2330.1
    · exact block2331.1
    · exact block2332.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([22631897535197102578, 2109092127739879899, 212673331786989463, 12173278022560283, 309262744735449] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2328.2.1
    · exact block2329.2.1
    · exact block2330.2.1
    · exact block2331.2.1
    · exact block2332.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([22773787901293496965, 2147155241973791693, 216998845589981330, 12435477260406512, 314327885730469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2328.2.2
    · exact block2329.2.2
    · exact block2330.2.2
    · exact block2331.2.2
    · exact block2332.2.2


theorem block2326 : Check 13 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
    79237775369575531211 80426524265217297474 81640728647501322869 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([44457525727081312075, 3639598264392438101, 227646134213246967, 6248518875007563, 231389784069] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2327.1
    · exact block2333.1
    · exact block2334.1
    · exact block2335.1
    · exact block2336.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([45003287620641585122, 3706831898296918704, 231894385581953452, 6347265635561980, 231493468532] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2327.2.1
    · exact block2333.2.1
    · exact block2334.2.1
    · exact block2335.2.1
    · exact block2336.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([45561966649748078317, 3775383876505582049, 236223505551501330, 6447598341167655, 231597199455] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2327.2.2
    · exact block2333.2.2
    · exact block2334.2.2
    · exact block2335.2.2
    · exact block2336.2.2


theorem block2325 : Check 14 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
    121902039744582777939 123823432371527035842 125783467394406145981 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([79237775369575531211, 4806470497435804361, 172651173758202428, 1952589915458700, 399334251829698] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2326.1
    · exact block2337.1
    · exact block2338.1
    · exact block2339.1
    · exact block2340.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([80426524265217297474, 4890109814848664575, 175299374954697195, 1955407797365589, 391971193249390] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2326.2.1
    · exact block2337.2.1
    · exact block2338.2.1
    · exact block2339.2.1
    · exact block2340.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 2 (many cos48 48 19 1 start))
      (fun i => ([81640728647501322869, 4975271194971369515, 177989334895990806, 1958413977336550, 384743897207378] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2326.2.2
    · exact block2337.2.2
    · exact block2338.2.2
    · exact block2339.2.2
    · exact block2340.2.2


theorem block2112 : Check 15 6 (many cos48 48 19 1 start)
    576263136629450093779469 625772996174661688264448 686002871725081160581285 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 6 (many cos48 48 19 1 start)
      (fun i => ([519260915984924117792417, 4070428834995406614494, 121902039744582777939, 5093187392060862535, 110859227372564625, 6976192458350131, 1509588358956188] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2113.1
    · exact block2273.1
    · exact block2325.1
    · exact block2341.1
    · exact block2342.1
    · exact block2343.1
    · exact block2344.1
  · refine merge cos48 48 (charge 2240 4 2) 14 6 (many cos48 48 19 1 start)
      (fun i => ([568485309583834343721160, 4083549746842302014808, 123823432371527035842, 5171893079303270269, 111588545430433560, 6803971106029666, 1455943498644090] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2113.2.1
    · exact block2273.2.1
    · exact block2325.2.1
    · exact block2341.2.1
    · exact block2342.2.1
    · exact block2343.2.1
    · exact block2344.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 6 (many cos48 48 19 1 start)
      (fun i => ([628402781525838015488137, 4098704369528368189844, 125783467394406145981, 5251902535752465978, 112338614724682878, 6636348261322811, 1404204966650457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2113.2.2
    · exact block2273.2.2
    · exact block2325.2.2
    · exact block2341.2.2
    · exact block2342.2.2
    · exact block2343.2.2
    · exact block2344.2.2


theorem block2351 : Check 9 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    821139064288775653800 824592094406682642954 828810226001926820076 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([525885599415046965680, 23257585385804400372, 1468248997156555306, 48851071913014021, 460927660449631, 84098860793125] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2352.1
    · exact block2353.1
    · exact block2354.1
    · exact block2355.1
    · exact block2356.1
    · exact block2357.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([534301933529823552754, 22863137564896463132, 1444071060914569108, 48206392517891262, 458964293270706, 84820200585535] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2352.2.1
    · exact block2353.2.1
    · exact block2354.2.1
    · exact block2355.2.1
    · exact block2356.2.1
    · exact block2357.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([543394058991657509972, 22475937054396417020, 1420296538455091686, 47570450762141386, 457016748121409, 85547727514027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2352.2.2
    · exact block2353.2.2
    · exact block2354.2.2
    · exact block2355.2.2
    · exact block2356.2.2
    · exact block2357.2.2


theorem block2350 : Check 10 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    1174000217569300956968 1172127040562450627922 1171104205446554089316 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([821139064288775653800, 31121369511083961236, 999704134185209983, 17195611602467220, 3301012807702046, 611339045742194] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2351.1
    · exact block2358.1
    · exact block2359.1
    · exact block2360.1
    · exact block2361.1
    · exact block2362.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([824592094406682642954, 30637460256730664984, 987316486559152237, 17243114266296275, 3352705514193000, 625579489253239] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2351.2.1
    · exact block2358.2.1
    · exact block2359.2.1
    · exact block2360.2.1
    · exact block2361.2.1
    · exact block2362.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([828810226001926820076, 30161390349239265232, 975094271576945721, 17292469074457314, 3405283880962363, 640151647600435] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2351.2.2
    · exact block2358.2.2
    · exact block2359.2.2
    · exact block2360.2.2
    · exact block2361.2.2
    · exact block2362.2.2


theorem block2349 : Check 11 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    1518273777955661507098 1512653746553579570348 1507949951404609470150 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1174000217569300956968, 30881846200599404681, 709030559757204601, 76926457470528029, 11362865489301040, 960317290374805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2350.1
    · exact block2363.1
    · exact block2364.1
    · exact block2365.1
    · exact block2366.1
    · exact block2367.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1172127040562450627922, 30489157103210394549, 710173613030187839, 78328796601663924, 11628209634760107, 988435590736278] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2350.2.1
    · exact block2363.2.1
    · exact block2364.2.1
    · exact block2365.2.1
    · exact block2366.2.1
    · exact block2367.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1171104205446554089316, 30102312355827947373, 711432833602925500, 79759429628777501, 11899982686524953, 1017377201084087] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2350.2.2
    · exact block2363.2.2
    · exact block2364.2.2
    · exact block2365.2.2
    · exact block2366.2.2
    · exact block2367.2.2


theorem block2348 : Check 12 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    1911583614882258866572 1906115148983874367138 1901652338284501531584 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1518273777955661507098, 31087525558277231337, 1634738070243706149, 197968043387394075, 14860285708399888, 587256450415097] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2349.1
    · exact block2368.1
    · exact block2369.1
    · exact block2370.1
    · exact block2371.1
    · exact block2372.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1512653746553579570348, 30954038794127394359, 1662749065008404116, 202177136205021414, 15220748123174513, 600660700906700] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2349.2.1
    · exact block2368.2.1
    · exact block2369.2.1
    · exact block2370.2.1
    · exact block2371.2.1
    · exact block2372.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1507949951404609470150, 30826292798315033377, 1691352812092360554, 206481059207761262, 15590022592849778, 614370906200697] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2349.2.2
    · exact block2368.2.2
    · exact block2369.2.2
    · exact block2370.2.2
    · exact block2371.2.2
    · exact block2372.2.2


theorem block2373 : Check 12 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
    45982982706698743450 46384901452518883921 46799664949651978475 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([25728818356911526586, 1853324857350598226, 207616974996237912, 13674528691589414, 448323308866245] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2374.1
    · exact block2375.1
    · exact block2376.1
    · exact block2377.1
    · exact block2378.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([25749399440615276897, 1886661814156994020, 211965895410283562, 13990936967525298, 457251615002490] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2374.2.1
    · exact block2375.2.1
    · exact block2376.2.1
    · exact block2377.2.1
    · exact block2378.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([25774841424152393507, 1920680353285131361, 216410355432733748, 14314701412374521, 466357727308716] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2374.2.2
    · exact block2375.2.2
    · exact block2376.2.2
    · exact block2377.2.2
    · exact block2378.2.2


theorem block2347 : Check 13 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    2532199521013851167000 2533837358024282555236 2536672547773661154302 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1911583614882258866572, 45982982706698743450, 3502956205808783167, 249767111267923416, 8568802782060001, 29928382964559] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2348.1
    · exact block2373.1
    · exact block2379.1
    · exact block2380.1
    · exact block2381.1
    · exact block2382.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1906115148983874367138, 46384901452518883921, 3569920859107958909, 254719598502320585, 8722870881474576, 30081256168114] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2348.2.1
    · exact block2373.2.1
    · exact block2379.2.1
    · exact block2380.2.1
    · exact block2381.2.1
    · exact block2382.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([1901652338284501531584, 46799664949651978475, 3638259795126737554, 259772765098789890, 8879743281742106, 30234910243004] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2348.2.2
    · exact block2373.2.2
    · exact block2379.2.2
    · exact block2380.2.2
    · exact block2381.2.2
    · exact block2382.2.2


theorem block2384 : Check 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
    43646427332706426637 44158250332830741233 44682403514754850516 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([22379455012757924533, 2000167815589081512, 203500152583807491, 11773089810136877, 305453706255635] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2385.1
    · exact block2386.1
    · exact block2387.1
    · exact block2388.1
    · exact block2389.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([22499483055480639777, 2035826862746822959, 207599199584269389, 12025128948981766, 310466186602246] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2385.2.1
    · exact block2386.2.1
    · exact block2387.2.1
    · exact block2388.2.1
    · exact block2389.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([22624005748125036612, 2072186142899721720, 211784041911132928, 12282582588148739, 315560921505639] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2385.2.2
    · exact block2386.2.2
    · exact block2387.2.2
    · exact block2388.2.2
    · exact block2389.2.2


theorem block2383 : Check 13 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
    77497197860864138341 78629598751740366889 79786339120073802212 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([43646427332706426637, 3535638337307093349, 223601936602639674, 6225307784865662, 468882619472] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2384.1
    · exact block2390.1
    · exact block2391.1
    · exact block2392.1
    · exact block2393.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([44158250332830741233, 3600396725245244621, 227742529734313158, 6323324888013706, 469181732144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2384.2.1
    · exact block2390.2.1
    · exact block2391.2.1
    · exact block2392.2.1
    · exact block2393.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([44682403514754850516, 3666415245717395287, 231961375134754853, 6422910145284465, 469481035628] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2384.2.2
    · exact block2390.2.2
    · exact block2391.2.2
    · exact block2392.2.2
    · exact block2393.2.2


theorem block2346 : Check 14 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    3508531266652719491482 3524938086288232526190 3542847382184820222030 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([2532199521013851167000, 77497197860864138341, 4689212664192504598, 170304422952822262, 1932373736293850, 384897731170881] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2347.1
    · exact block2383.1
    · exact block2394.1
    · exact block2395.1
    · exact block2396.1
    · exact block2397.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([2533837358024282555236, 78629598751740366889, 4770147565096357758, 172898404091241010, 1935901036847514, 377929138903432] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2347.2.1
    · exact block2383.2.1
    · exact block2394.2.1
    · exact block2395.2.1
    · exact block2396.2.1
    · exact block2397.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([2536672547773661154302, 79786339120073802212, 4852544013281660479, 175532989487413763, 1939609316683000, 371086713340169] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2347.2.2
    · exact block2383.2.2
    · exact block2394.2.2
    · exact block2395.2.2
    · exact block2396.2.2
    · exact block2397.2.2


theorem block2400 : Check 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
    41301363351747538164 41842035520530866118 42393812074282204591 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([20245954973580227180, 2031426653941023801, 187383771818622290, 9497075304879226, 179888327253149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2401.1
    · exact block2402.1
    · exact block2403.1
    · exact block2404.1
    · exact block2405.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([20417817881708270110, 2066159625925297875, 190928067018741508, 9679769761406396, 182149412838259] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2401.2.1
    · exact block2402.2.1
    · exact block2403.2.1
    · exact block2404.2.1
    · exact block2405.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([20593854423234761159, 2101537372109755113, 194541494839797776, 9865992978506553, 184438918877888] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2401.2.2
    · exact block2402.2.2
    · exact block2403.2.2
    · exact block2404.2.2
    · exact block2405.2.2


theorem block2399 : Check 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
    72791502334015551284 73870390307891106766 74970045700531975095 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([41301363351747538164, 3356875512278555991, 187664565114879057, 4090803813672290, 17474952809659] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2400.1
    · exact block2406.1
    · exact block2407.1
    · exact block2408.1
    · exact block2409.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([41842035520530866118, 3414438443942919505, 190830179938519104, 4145137637613923, 17407055548786] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2400.2.1
    · exact block2406.2.1
    · exact block2407.2.1
    · exact block2408.2.1
    · exact block2409.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([42393812074282204591, 3473043260333371424, 194050147550201153, 4200205363263489, 17339422096237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2400.2.2
    · exact block2406.2.2
    · exact block2407.2.2
    · exact block2408.2.2
    · exact block2409.2.2


theorem block2398 : Check 14 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
    109387909437030830732 111038437267062503782 112719149741417951495 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([72791502334015551284, 4177947254466421682, 129279268585177873, 1890293704135716, 602326419205883] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2399.1
    · exact block2410.1
    · exact block2411.1
    · exact block2412.1
    · exact block2413.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([73870390307891106766, 4244367938270156620, 130990579741572311, 1872190239521016, 588715721733505] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2399.2.1
    · exact block2410.2.1
    · exact block2411.2.1
    · exact block2412.2.1
    · exact block2413.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 19 1 start)))
      (fun i => ([74970045700531975095, 4311891252647541125, 132726067179433643, 1854431439450814, 575412583550870] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2399.2.2
    · exact block2410.2.2
    · exact block2411.2.2
    · exact block2412.2.2
    · exact block2413.2.2


theorem block2345 : Check 15 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
    4779444338438133030698 4814633475077370455898 4851665030560712315452 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([3508531266652719491482, 109387909437030830732, 4220994926565302369, 91711644254515030, 9993722918670575, 1804718082446523] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2346.1
    · exact block2398.1
    · exact block2414.1
    · exact block2415.1
    · exact block2416.1
    · exact block2417.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([3524938086288232526190, 111038437267062503782, 4278635111680396110, 91649904672393274, 9726355211332554, 1734714393718164] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2346.2.1
    · exact block2398.2.1
    · exact block2414.2.1
    · exact block2415.2.1
    · exact block2416.2.1
    · exact block2417.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 16 1 (many cos48 48 19 1 start))
      (fun i => ([3542847382184820222030, 112719149741417951495, 4337166469708691875, 91609853367589545, 9466828360810530, 1667426096653046] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2346.2.2
    · exact block2398.2.2
    · exact block2414.2.2
    · exact block2415.2.2
    · exact block2416.2.2
    · exact block2417.2.2


theorem block2421 : Check 12 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
    38301986341719640939 38810996222692481015 39329296076353788342 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([18578679887305154851, 1945844222559850284, 163512260244824861, 7214972342597990, 86207068546967] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2422.1
    · exact block2423.1
    · exact block2424.1
    · exact block2425.1
    · exact block2426.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([18765768034200735119, 1977064653386172423, 166356249657935200, 7336552429626979, 86955741491149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2422.2.1
    · exact block2423.2.1
    · exact block2424.2.1
    · exact block2425.2.1
    · exact block2426.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([18956549333006904382, 2008824275032331666, 169250955879125169, 7460194603987323, 87710916352015] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2422.2.2
    · exact block2423.2.2
    · exact block2424.2.2
    · exact block2425.2.2
    · exact block2426.2.2


theorem block2420 : Check 13 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
    66082245959233858627 67026084183881219255 67986340661278259966 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([38301986341719640939, 3016249239060385958, 148762481160391187, 2460220117697474, 77444588463898] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2421.1
    · exact block2427.1
    · exact block2428.1
    · exact block2429.1
    · exact block2430.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([38810996222692481015, 3063788057063180243, 150999948236613669, 2486117106003437, 76812475778641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2421.2.1
    · exact block2427.2.1
    · exact block2428.2.1
    · exact block2429.2.1
    · exact block2430.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([39329296076353788342, 3112114108079077690, 153271633815638141, 2512298136152526, 76185522478368] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2421.2.2
    · exact block2427.2.2
    · exact block2428.2.2
    · exact block2429.2.2
    · exact block2430.2.2


theorem block2419 : Check 14 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
    96655901397575331083 98027381362571963839 99421730306033333062 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([66082245959233858627, 3528536943029791311, 93671999324766410, 2620843874976720, 835306644343318] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2420.1
    · exact block2431.1
    · exact block2432.1
    · exact block2433.1
    · exact block2434.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([67026084183881219255, 3579228709186489210, 94667232906514523, 2576373042620619, 813123629913909] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2420.2.1
    · exact block2431.2.1
    · exact block2432.2.1
    · exact block2433.2.1
    · exact block2434.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([67986340661278259966, 3630682059860138894, 95675855460630365, 2532754976165192, 791529723846690] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2420.2.2
    · exact block2431.2.2
    · exact block2432.2.2
    · exact block2433.2.2
    · exact block2434.2.2


theorem block2418 : Check 15 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
    126608916348914530099 128262069590070468191 129944121621102085598 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([96655901397575331083, 3424903347311121750, 86746957062233511, 13699718549637354, 2091888110514089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2419.1
    · exact block2435.1
    · exact block2436.1
    · exact block2437.1
    · exact block2438.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([98027381362571963839, 3464376679235825813, 85906894271989505, 13307336606137226, 2004659980484906] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2419.2.1
    · exact block2435.2.1
    · exact block2436.2.1
    · exact block2437.2.1
    · exact block2438.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 2 (many cos48 48 19 1 start))
      (fun i => ([99421730306033333062, 3504452539156433586, 85098263918208983, 12927361311538445, 1921069113189876] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2419.2.2
    · exact block2435.2.2
    · exact block2436.2.2
    · exact block2437.2.2
    · exact block2438.2.2


theorem block2111 : Check 16 6 (many cos48 48 19 1 start)
    641841749036138946663913 691872348911948346119116 752647026050870654344429 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 6 (many cos48 48 19 1 start)
      (fun i => ([576263136629450093779469, 4779444338438133030698, 126608916348914530099, 3556081146537169265, 221804310093468671, 33083451770200121, 2926935751980054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2112.1
    · exact block2345.1
    · exact block2418.1
    · exact block2439.1
    · exact block2440.1
    · exact block2441.1
    · exact block2442.1
  · refine merge cos48 48 (charge 2240 4 2) 15 6 (many cos48 48 19 1 start)
      (fun i => ([625772996174661688264448, 4814633475077370455898, 128262069590070468191, 3562356669585806197, 215629638053420917, 31877918774554841, 2783129417496115] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2112.2.1
    · exact block2345.2.1
    · exact block2418.2.1
    · exact block2439.2.1
    · exact block2440.2.1
    · exact block2441.2.1
    · exact block2442.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 6 (many cos48 48 19 1 start)
      (fun i => ([686002871725081160581285, 4851665030560712315452, 129944121621102085598, 3569625807589268145, 209662208391815951, 30719967173170628, 2646388582083591] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2112.2.2
    · exact block2345.2.2
    · exact block2418.2.2
    · exact block2439.2.2
    · exact block2440.2.2
    · exact block2441.2.2
    · exact block2442.2.2


theorem block2450 : Check 9 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    700749615506663986885 703502535506403119706 706818525196129433821 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([452838317877590834435, 19744748193705595005, 1188799652101831508, 36033315698349379, 321185268466207, 108422831209225] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2451.1
    · exact block2452.1
    · exact block2453.1
    · exact block2454.1
    · exact block2455.1
    · exact block2456.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([459409214985752464764, 19437090917081637759, 1171098197004111051, 35616148867201566, 321102754134451, 109479373842311] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2451.2.1
    · exact block2452.2.1
    · exact block2453.2.1
    · exact block2454.2.1
    · exact block2455.2.1
    · exact block2456.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([466480283246183616855, 19134614082840963019, 1153664092633241743, 35203970508361383, 321028709374299, 110546212114453] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2451.2.2
    · exact block2452.2.2
    · exact block2453.2.2
    · exact block2454.2.2
    · exact block2455.2.2
    · exact block2456.2.2


theorem block2449 : Check 10 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    987529393355553110615 986370879966981826628 985832733081609735929 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([700749615506663986885, 25468011722704028445, 762995866092736372, 15888253548523025, 3619154730758416, 601041118652160] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2450.1
    · exact block2457.1
    · exact block2458.1
    · exact block2459.1
    · exact block2460.1
    · exact block2461.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([703502535506403119706, 25108377540551710293, 754787070237505607, 15991511839298023, 3676097465289825, 614921912323496] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2450.2.1
    · exact block2457.2.1
    · exact block2458.2.1
    · exact block2459.2.1
    · exact block2460.2.1
    · exact block2461.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([706818525196129433821, 24754047986047944026, 746678447527674481, 16096713057748954, 3734014180073073, 629123277128764] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2450.2.2
    · exact block2457.2.2
    · exact block2458.2.2
    · exact block2459.2.2
    · exact block2460.2.2
    · exact block2461.2.2


theorem block2448 : Check 11 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    1266444947273729746017 1262801408116009321996 1259823569040627435637 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([987529393355553110615, 24674115060850311777, 623013555102442254, 79532984006119250, 10801933618699503, 845865487197726] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2449.1
    · exact block2462.1
    · exact block2463.1
    · exact block2464.1
    · exact block2465.1
    · exact block2466.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([986370879966981826628, 24400267676670988336, 626025605695027411, 80942532667902182, 11045171041066019, 869089306220609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2449.2.1
    · exact block2462.2.1
    · exact block2463.2.1
    · exact block2464.2.1
    · exact block2465.2.1
    · exact block2466.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([985832733081609735929, 24130267209728953378, 629142480956753591, 82379567861509027, 11294059631245872, 892950751175949] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2449.2.2
    · exact block2462.2.2
    · exact block2463.2.2
    · exact block2464.2.2
    · exact block2465.2.2
    · exact block2466.2.2


theorem block2447 : Check 12 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    1607240136640457937379 1604542052461521996168 1602582410957027852675 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([1266444947273729746017, 26084177532979949457, 1603063611311174389, 184996892118030822, 12715219816985327, 434394677513416] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2448.1
    · exact block2467.1
    · exact block2468.1
    · exact block2469.1
    · exact block2470.1
    · exact block2471.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([1262801408116009321996, 26038370441178117822, 1630150307009363132, 188710207524018708, 12999224608008071, 442908837338386] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2448.2.1
    · exact block2467.2.1
    · exact block2468.2.1
    · exact block2469.2.1
    · exact block2470.2.1
    · exact block2471.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([1259823569040627435637, 25997012300304350823, 1657773493129932015, 192501995131263294, 13289608770664385, 451589875169184] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2448.2.2
    · exact block2467.2.2
    · exact block2468.2.2
    · exact block2469.2.2
    · exact block2470.2.2
    · exact block2471.2.2


theorem block2472 : Check 12 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    41579354662921895065 41996948512626903602 42425345425673596367 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([22239191345898036905, 1803328723089527432, 189391045671625390, 11350403965915000, 308469329959334] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2473.1
    · exact block2474.1
    · exact block2475.1
    · exact block2476.1
    · exact block2477.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([22310926606623445082, 1834449417620662682, 193106670269673931, 11589049241973671, 313556426426578] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2473.2.1
    · exact block2474.2.1
    · exact block2475.2.1
    · exact block2476.2.1
    · exact block2477.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([22386699614370307871, 1866167539885192182, 196898269117836748, 11832731085389718, 318727416324882] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2473.2.2
    · exact block2474.2.2
    · exact block2475.2.2
    · exact block2476.2.2
    · exact block2477.2.2


theorem block2446 : Check 13 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    2170252833705907787669 2174362354317954453020 2179368235799681692601 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([1607240136640457937379, 41579354662921895065, 3244359908018506299, 211907265460781130, 6151519324702556, 1604145373525] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2447.1
    · exact block2472.1
    · exact block2478.1
    · exact block2479.1
    · exact block2480.1
    · exact block2481.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([1604542052461521996168, 41996948512626903602, 3302289539743022166, 215742499042062853, 6247297797995196, 1606038684071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2447.2.1
    · exact block2472.2.1
    · exact block2478.2.1
    · exact block2479.2.1
    · exact block2480.2.1
    · exact block2481.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([1602582410957027852675, 42425345425673596367, 3361321419448653810, 219648688653160996, 6344590772793865, 1607934229218] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2447.2.2
    · exact block2472.2.2
    · exact block2478.2.2
    · exact block2479.2.2
    · exact block2480.2.2
    · exact block2481.2.2


theorem block2483 : Check 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    39877988892715018655 40366579957335242135 40865432899274938724 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([19930029097187468367, 1912852556607187268, 180865170222745940, 9417806210639380, 187841161480589] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2484.1
    · exact block2485.1
    · exact block2486.1
    · exact block2487.1
    · exact block2488.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([20073910471240521431, 1945077835533308636, 184244263096418906, 9598138152245408, 190254165146551] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2484.2.1
    · exact block2485.2.1
    · exact block2486.2.1
    · exact block2487.2.1
    · exact block2488.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([20221645479154701652, 1977894535817764401, 187688582935265795, 9781936639763172, 192698166207580] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2484.2.2
    · exact block2485.2.2
    · exact block2486.2.2
    · exact block2487.2.2
    · exact block2488.2.2


theorem block2482 : Check 13 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    70059709045668925343 71058346620809476511 72076311062791771172 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([39877988892715018655, 3204745807342018287, 183761894855780217, 4164566149127002, 12631306685695] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2483.1
    · exact block2489.1
    · exact block2490.1
    · exact block2491.1
    · exact block2492.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([40366579957335242135, 3259064222446881399, 186833735365209964, 4220056313165923, 12589569552157] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2483.2.1
    · exact block2489.2.1
    · exact block2490.2.1
    · exact block2491.2.1
    · exact block2492.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([40865432899274938724, 3314355821908222005, 189957886567752437, 4276298221866685, 12547970329000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2483.2.2
    · exact block2489.2.2
    · exact block2490.2.2
    · exact block2491.2.2
    · exact block2492.2.2


theorem block2445 : Check 14 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    3042385260324000935275 3059149345147619018162 3077046642699817051209 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([2170252833705907787669, 70059709045668925343, 4028339753047540090, 128008609607347001, 1789978631349098, 558093137706333] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2446.1
    · exact block2482.1
    · exact block2493.1
    · exact block2494.1
    · exact block2495.1
    · exact block2496.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([2174362354317954453020, 71058346620809476511, 4091706777175376750, 129697101875329644, 1775187833953945, 545948681626341] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2446.2.1
    · exact block2482.2.1
    · exact block2493.2.1
    · exact block2494.2.1
    · exact block2495.2.1
    · exact block2496.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([2179368235799681692601, 72076311062791771172, 4156115386175221625, 131409196466607744, 1760686449896474, 534068496513889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2446.2.2
    · exact block2482.2.2
    · exact block2493.2.2
    · exact block2494.2.2
    · exact block2495.2.2
    · exact block2496.2.2


theorem block2499 : Check 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    37701125558575772130 38191594427572248287 38691076406936244751 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([18379859432016805442, 1900332951208994077, 161868264139413331, 7259578907870278, 91103280577827] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2500.1
    · exact block2501.1
    · exact block2502.1
    · exact block2503.1
    · exact block2504.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([18556111964394080047, 1930695466458327270, 164675744940269170, 7382193288712040, 91916731644045] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2500.2.1
    · exact block2501.2.1
    · exact block2502.2.1
    · exact block2503.2.1
    · exact block2504.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([18735929393917918439, 1961580756133174041, 167533193189881344, 7506891508155970, 92737445924418] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2500.2.2
    · exact block2501.2.2
    · exact block2502.2.2
    · exact block2503.2.2
    · exact block2504.2.2


theorem block2498 : Check 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    65093210355355297314 66011347987566558655 66945495175921009623 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([37701125558575772130, 2968034873699332696, 148582680292356750, 2521800136359336, 70242237800179] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2499.1
    · exact block2505.1
    · exact block2506.1
    · exact block2507.1
    · exact block2508.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([38191594427572248287, 3014686864537401956, 150816041980841154, 2548703071859747, 69696115962195] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2499.2.1
    · exact block2505.2.1
    · exact block2506.2.1
    · exact block2507.2.1
    · exact block2508.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([38691076406936244751, 3062109784575670605, 153083546627928986, 2575903295843703, 69154240131617] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2499.2.2
    · exact block2505.2.2
    · exact block2506.2.2
    · exact block2507.2.2
    · exact block2508.2.2


theorem block2497 : Check 14 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    95381195502033875514 96722535225706348103 98086247949571034439 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([65093210355355297314, 3492111488894309041, 94096844569231546, 2497021532250235, 804017301908828] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2498.1
    · exact block2509.1
    · exact block2510.1
    · exact block2511.1
    · exact block2512.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([66011347987566558655, 3542187739727275728, 95106981621547781, 2455898229895235, 783063627986835] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2498.2.1
    · exact block2509.2.1
    · exact block2510.2.1
    · exact block2511.2.1
    · exact block2512.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([66945495175921009623, 3593014939628387802, 96130548897316370, 2415549580265886, 762656032426323] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2498.2.2
    · exact block2509.2.2
    · exact block2510.2.2
    · exact block2511.2.2
    · exact block2512.2.2


theorem block2444 : Check 15 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    4140052860900825763943 4171709845282480322400 4204750895755431769903 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([3042385260324000935275, 95381195502033875514, 3398497088224510103, 84958090991045320, 13175082400743054, 2034629880081234] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2445.1
    · exact block2497.1
    · exact block2513.1
    · exact block2514.1
    · exact block2515.1
    · exact block2516.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([3059149345147619018162, 96722535225706348103, 3437823436411574753, 84194562540952095, 12802694151616231, 1950933935292719] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2445.2.1
    · exact block2497.2.1
    · exact block2513.2.1
    · exact block2514.2.1
    · exact block2515.2.1
    · exact block2516.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([3077046642699817051209, 98086247949571034439, 3477743153267378824, 83460397473617122, 12441923038449880, 1870680882620662] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2445.2.2
    · exact block2497.2.2
    · exact block2513.2.2
    · exact block2514.2.2
    · exact block2515.2.2
    · exact block2516.2.2


theorem block2520 : Check 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    34619558190562995549 35062979974408377965 35513695447529192454 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([16958077030478175229, 1776045564592232122, 136907181277157548, 5214989875754630, 29038541939627] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2521.1
    · exact block2522.1
    · exact block2523.1
    · exact block2524.1
    · exact block2525.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([17136515202845156581, 1802399722667177247, 139062624607245976, 5290532667830832, 29184642582085] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2521.2.1
    · exact block2522.2.1
    · exact block2523.2.1
    · exact block2524.2.1
    · exact block2525.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([17318033451623265670, 1829172194518443857, 141252722541169425, 5367181097424276, 29331478295806] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2521.2.2
    · exact block2522.2.2
    · exact block2523.2.2
    · exact block2524.2.2
    · exact block2525.2.2


theorem block2519 : Check 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    58132147246635104837 58908344358257602949 59696762563002077046 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([34619558190562995549, 2594372426004780784, 112857735420657191, 1448873079852316, 166253711426020] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2520.1
    · exact block2526.1
    · exact block2527.1
    · exact block2528.1
    · exact block2529.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([35062979974408377965, 2631467601990412790, 114346860586626273, 1458456429045177, 164269257340403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2520.2.1
    · exact block2526.2.1
    · exact block2527.2.1
    · exact block2528.2.1
    · exact block2529.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([35513695447529192454, 2669118268016176198, 115855986017953096, 1468136595872266, 162308490293012] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2520.2.2
    · exact block2526.2.2
    · exact block2527.2.2
    · exact block2528.2.2
    · exact block2529.2.2


theorem block2518 : Check 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    82796388701536453029 83873435407906701125 84966913559014903294 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([58132147246635104837, 2862435616975652772, 67603730725360232, 3919246016980003, 1053194321507522] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2519.1
    · exact block2530.1
    · exact block2531.1
    · exact block2532.1
    · exact block2533.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([58908344358257602949, 2899005453925421703, 68074432562720901, 3840987373491103, 1021840049294227] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2519.2.1
    · exact block2530.2.1
    · exact block2531.2.1
    · exact block2532.2.1
    · exact block2533.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([59696762563002077046, 2936068780435016290, 68553188424197791, 3764422591534781, 991419213927247] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2519.2.2
    · exact block2530.2.2
    · exact block2531.2.2
    · exact block2532.2.2
    · exact block2533.2.2


theorem block2517 : Check 15 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
    107401596168626765573 108614725688435303101 109849412638892639502 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([82796388701536453029, 2721339629298310783, 93477744369650503, 17320820410183954, 2297394669145480] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2518.1
    · exact block2534.1
    · exact block2535.1
    · exact block2536.1
    · exact block2537.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([83873435407906701125, 2745431919014254927, 91879322075722074, 16799297758511391, 2197104395304267] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2518.2.1
    · exact block2534.2.1
    · exact block2535.2.1
    · exact block2536.2.1
    · exact block2537.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 19 1 start)))
      (fun i => ([84966913559014903294, 2769944886336199373, 90328243120258377, 16295096229610571, 2101192184650119] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2518.2.2
    · exact block2534.2.2
    · exact block2535.2.2
    · exact block2536.2.2
    · exact block2537.2.2


theorem block2443 : Check 16 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
    5365536679733506782625 5408009724377053925314 5452154600151212027379 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([4140052860900825763943, 107401596168626765573, 3169056937673509379, 270529954965179638, 37118484655975579, 2928264680642826] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2444.1
    · exact block2517.1
    · exact block2538.1
    · exact block2539.1
    · exact block2540.1
    · exact block2541.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([4171709845282480322400, 108614725688435303101, 3155008187691430632, 262555362465030793, 35734576829779985, 2784361218077637] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2444.2.1
    · exact block2517.2.1
    · exact block2538.2.1
    · exact block2539.2.1
    · exact block2540.2.1
    · exact block2541.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 17 1 (many cos48 48 19 1 start))
      (fun i => ([4204750895755431769903, 109849412638892639502, 3142104421202893185, 254852397575983342, 34406105071781503, 2647529591154608] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2444.2.2
    · exact block2517.2.2
    · exact block2538.2.2
    · exact block2539.2.2
    · exact block2540.2.2
    · exact block2541.2.2


theorem block2546 : Check 12 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
    30802759225160372757 31175123821381961368 31553003447104250696 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([15393069602956652933, 1579644414838891837, 110823351591099771, 3523018767584741, 2329046467432] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2547.1
    · exact block2548.1
    · exact block2549.1
    · exact block2550.1
    · exact block2551.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([15555083555982235384, 1601094851646103480, 112380662369456152, 3565882425563054, 2332359120798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2547.2.1
    · exact block2548.2.1
    · exact block2549.2.1
    · exact block2550.2.1
    · exact block2551.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([15719582252651700336, 1622855113355648904, 113960254467174149, 3609275299106450, 2335676485822] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2547.2.2
    · exact block2548.2.2
    · exact block2549.2.2
    · exact block2550.2.2
    · exact block2551.2.2


theorem block2545 : Check 13 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
    50132618272015380493 50749438730465010064 51375015477152024776 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([30802759225160372757, 2166485505137760799, 81746951627540866, 985034861072688, 282940696100909] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2546.1
    · exact block2552.1
    · exact block2553.1
    · exact block2554.1
    · exact block2555.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([31175123821381961368, 2194275472667503466, 82673408796398353, 984144694400258, 278542900540765] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2546.2.1
    · exact block2552.2.1
    · exact block2553.2.1
    · exact block2554.2.1
    · exact block2555.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([31553003447104250696, 2222437857945744212, 83610652764032128, 983315149198756, 274213460668070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2546.2.2
    · exact block2552.2.2
    · exact block2553.2.2
    · exact block2554.2.2
    · exact block2555.2.2


theorem block2544 : Check 14 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
    69586238541340302133 70400201568480270424 71225643748059468280 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([50132618272015380493, 2252484960179139005, 51193969717807520, 5772132960915532, 1273566244695756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2545.1
    · exact block2556.1
    · exact block2557.1
    · exact block2558.1
    · exact block2559.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([50749438730465010064, 2277521358879550505, 51257931929028478, 5646582196434535, 1231935649766733] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2545.2.1
    · exact block2556.2.1
    · exact block2557.2.1
    · exact block2558.2.1
    · exact block2559.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([51375015477152024776, 2302862466078571283, 51328863104230313, 5524036675905330, 1191665884273448] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2545.2.2
    · exact block2556.2.2
    · exact block2557.2.2
    · exact block2558.2.2
    · exact block2559.2.2


theorem block2543 : Check 15 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
    90329746266116896357 91152223025755579784 91991422384690822624 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([69586238541340302133, 2167314192124600282, 112070389705186398, 21121088822045205, 2464374534366991] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2544.1
    · exact block2560.1
    · exact block2561.1
    · exact block2562.1
    · exact block2563.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([70400201568480270424, 2178639858951591927, 109611280991343293, 20455723732655070, 2353042651585792] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2544.2.1
    · exact block2560.2.1
    · exact block2561.2.1
    · exact block2562.2.1
    · exact block2563.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([71225643748059468280, 2190306861939084648, 107222856776500629, 19813354149274619, 2246740356617141] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2544.2.2
    · exact block2560.2.2
    · exact block2561.2.2
    · exact block2562.2.2
    · exact block2563.2.2


theorem block2542 : Check 16 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
    123664004403452306669 123927965423188178488 124230495747794558872 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([90329746266116896357, 3016140622188602015, 327469399358485682, 40629476888888244, 2857769673657126] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2543.1
    · exact block2564.1
    · exact block2565.1
    · exact block2566.1
    · exact block2567.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([91152223025755579784, 2982573815131902416, 317531634252751162, 39090275956377597, 2718988981704274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2543.2.1
    · exact block2564.2.1
    · exact block2565.2.1
    · exact block2566.2.1
    · exact block2567.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 2 (many cos48 48 19 1 start))
      (fun i => ([91991422384690822624, 2950446948219943081, 307936862889375904, 37613184455298712, 2586947839350695] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2543.2.2
    · exact block2564.2.2
    · exact block2565.2.2
    · exact block2566.2.2
    · exact block2567.2.2


theorem block2110 : Check 17 6 (many cos48 48 19 1 start)
    714768520977950267860225 765295741179268690195844 826590453169607655540353 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 6 (many cos48 48 19 1 start)
      (fun i => ([641841749036138946663913, 5365536679733506782625, 123664004403452306669, 5974471607747130468, 644839594013117948, 50497381066373995, 1860372416693988] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2111.1
    · exact block2443.1
    · exact block2542.1
    · exact block2568.1
    · exact block2569.1
    · exact block2570.1
    · exact block2571.1
  · refine merge cos48 48 (charge 2240 4 2) 16 6 (many cos48 48 19 1 start)
      (fun i => ([691872348911948346119116, 5408009724377053925314, 123927965423188178488, 5828396465968640818, 623396433907129416, 48566117334256376, 1787127867741387] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2111.2.1
    · exact block2443.2.1
    · exact block2542.2.1
    · exact block2568.2.1
    · exact block2569.2.1
    · exact block2570.2.1
    · exact block2571.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 6 (many cos48 48 19 1 start)
      (fun i => ([752647026050870654344429, 5452154600151212027379, 124230495747794558872, 5687537494981433601, 602740522411208945, 46711324945758647, 1716767023096123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2111.2.2
    · exact block2443.2.2
    · exact block2542.2.2
    · exact block2568.2.2
    · exact block2569.2.2
    · exact block2570.2.2
    · exact block2571.2.2


theorem block2580 : Check 9 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    610447576944057209426 612810018426808878827 615606775413127737620 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([398163125641549721542, 17054797660920593142, 987402730395490822, 27675513516953626, 279555762166290, 123747973510322] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2581.1
    · exact block2582.1
    · exact block2583.1
    · exact block2584.1
    · exact block2585.1
    · exact block2586.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([403551083264358181929, 16808376691348787989, 973938306129408344, 27390014115547409, 280421256291372, 125036688730649] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2581.2.1
    · exact block2582.2.1
    · exact block2583.2.1
    · exact block2584.2.1
    · exact block2585.2.1
    · exact block2586.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([409327199063415861320, 16565801112604695978, 960660306499207465, 27107580662348805, 281295853990477, 126338824671105] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2581.2.2
    · exact block2582.2.2
    · exact block2583.2.2
    · exact block2584.2.2
    · exact block2585.2.2
    · exact block2586.2.2


theorem block2579 : Check 10 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    849894440782143306350 849271949646978114445 849124337372598997082 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([610447576944057209426, 21361073006450560318, 606990845043214520, 15495985036569745, 3731252850024742, 572529403886062] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2580.1
    · exact block2587.1
    · exact block2588.1
    · exact block2589.1
    · exact block2590.1
    · exact block2591.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([612810018426808878827, 21083885393023895945, 601274341106844115, 15627806336550419, 3789316926169946, 585430769965074] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2580.2.1
    · exact block2587.2.1
    · exact block2588.2.1
    · exact block2589.2.1
    · exact block2590.2.1
    · exact block2591.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([615606775413127737620, 20810467237985185871, 595623312226993896, 15761657052527162, 3848357437151205, 598622855167986] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2580.2.2
    · exact block2587.2.2
    · exact block2588.2.2
    · exact block2589.2.2
    · exact block2590.2.2
    · exact block2591.2.2


theorem block2578 : Check 11 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    1083513578790108538252 1081175995936072298791 1079346484995882484494 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([849894440782143306350, 20382921652253018175, 566937529652041375, 78625496850502886, 9986858719782327, 732245429080566] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2579.1
    · exact block2592.1
    · exact block2593.1
    · exact block2594.1
    · exact block2595.1
    · exact block2596.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([849271949646978114445, 20183498018223083965, 570791158162382747, 79966030058676646, 10201343916786512, 750933197843193] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2579.2.1
    · exact block2592.2.1
    · exact block2593.2.1
    · exact block2594.2.1
    · exact block2595.2.1
    · exact block2596.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([849124337372598997082, 19986772784827641826, 574740095934150586, 81331598100055022, 10420561960237653, 770097900550991] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2579.2.2
    · exact block2592.2.2
    · exact block2593.2.2
    · exact block2594.2.2
    · exact block2595.2.2
    · exact block2596.2.2


theorem block2577 : Check 12 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    1384559559938659637070 1383490057248028945179 1382988172559300923868 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1083513578790108538252, 22557228844108930265, 1529087753121476675, 168078966888016746, 10673540606235937, 311936970703579] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2578.1
    · exact block2597.1
    · exact block2598.1
    · exact block2599.1
    · exact block2600.1
    · exact block2601.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1081175995936072298791, 22557561880653303270, 1553945832306861683, 171239436485985201, 10891334548620667, 317110324396154] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2578.2.1
    · exact block2597.2.1
    · exact block2598.2.1
    · exact block2599.2.1
    · exact block2600.2.1
    · exact block2601.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1079346484995882484494, 22561470014210762599, 1579265310587327167, 174462147145590522, 11113592536669647, 322369476153537] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2578.2.2
    · exact block2597.2.2
    · exact block2598.2.2
    · exact block2599.2.2
    · exact block2600.2.2
    · exact block2601.2.2


theorem block2602 : Check 12 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    37600540011407609928 37993797606348034143 38395906442819777369 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([19667868759729742104, 1699269014794760993, 168318064700136473, 9238890000139206, 202568782003121] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2603.1
    · exact block2604.1
    · exact block2605.1
    · exact block2606.1
    · exact block2607.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([19759820120056760383, 1727020192333964849, 171386791514800651, 9414018863489405, 205271727042399] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2603.2.1
    · exact block2604.2.1
    · exact block2605.2.1
    · exact block2606.2.1
    · exact block2607.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([19855136792126277209, 1755269625217565523, 174513546389611293, 9592480118367805, 208010738408449] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2603.2.2
    · exact block2604.2.2
    · exact block2605.2.2
    · exact block2606.2.2
    · exact block2607.2.2


theorem block2576 : Check 13 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    1891880917655275940958 1896915463974573069529 1902644071793645017798 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1384559559938659637070, 37600540011407609928, 2922435428524976152, 175934855421991246, 4294620103974634, 5700608246504] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2577.1
    · exact block2602.1
    · exact block2608.1
    · exact block2609.1
    · exact block2610.1
    · exact block2611.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1383490057248028945179, 37993797606348034143, 2970830929034869707, 178823053253101127, 4352090338683112, 5687947695485] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2577.2.1
    · exact block2602.2.1
    · exact block2608.2.1
    · exact block2609.2.1
    · exact block2610.2.1
    · exact block2611.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1382988172559300923868, 38395906442819777369, 3020076368656477016, 181759638330087731, 4410342292397788, 5675315262440] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2577.2.2
    · exact block2602.2.2
    · exact block2608.2.2
    · exact block2609.2.2
    · exact block2610.2.2
    · exact block2611.2.2


theorem block2613 : Check 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    36100636891875332537 36537416452581498959 36982444144022086621 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([17942879458741571081, 1769604702456175948, 156803317997789318, 7373408666256431, 105694013575278] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2614.1
    · exact block2615.1
    · exact block2616.1
    · exact block2617.1
    · exact block2618.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([18087693581474540655, 1797510029629750072, 159499070196320846, 7498674238044779, 106710858739031] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2614.2.1
    · exact block2615.2.1
    · exact block2616.2.1
    · exact block2617.2.1
    · exact block2618.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([18235734446386968725, 1825891406060126517, 162242504265682840, 7626079593496320, 107737486614710] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2614.2.2
    · exact block2615.2.2
    · exact block2616.2.2
    · exact block2617.2.2
    · exact block2618.2.2


theorem block2612 : Check 13 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    62341134868417058081 63184414550329682279 64042550398718353197 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([36100636891875332537, 2825912282448832532, 147742548970625239, 2704808160842334, 51542531819054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2613.1
    · exact block2619.1
    · exact block2620.1
    · exact block2621.1
    · exact block2622.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([36537416452581498959, 2869960047009822724, 149957916062039947, 2734642221832752, 51199067624671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2613.2.1
    · exact block2619.2.1
    · exact block2620.2.1
    · exact block2621.2.1
    · exact block2622.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([36982444144022086621, 2914731016653733040, 152207098607490172, 2764813394120371, 50857892174141] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2613.2.2
    · exact block2619.2.2
    · exact block2620.2.2
    · exact block2621.2.2
    · exact block2622.2.2


theorem block2575 : Check 14 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    2658381513755562285272 2673858134052629943367 2690207281019708018672 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1891880917655275940958, 62341134868417058081, 3381783759054116134, 95261368004953587, 2175432775347657, 717280985219332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2576.1
    · exact block2612.1
    · exact block2623.1
    · exact block2624.1
    · exact block2625.1
    · exact block2626.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1896915463974573069529, 63184414550329682279, 3429997346808467587, 96310017107509080, 2143021910779477, 699611904945719] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2576.2.1
    · exact block2612.2.1
    · exact block2623.2.1
    · exact block2624.2.1
    · exact block2625.2.1
    · exact block2626.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([1902644071793645017798, 64042550398718353197, 3478929892524317579, 97372225808193713, 2111192185856280, 682378074461447] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2576.2.2
    · exact block2612.2.2
    · exact block2623.2.2
    · exact block2624.2.2
    · exact block2625.2.2
    · exact block2626.2.2


theorem block2629 : Check 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    33864814180831475073 34286667074236549497 34715556400568479473 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([16658808569108306993, 1719720391114875053, 136440601899673511, 5408596158842971, 37060008064270] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2630.1
    · exact block2631.1
    · exact block2632.1
    · exact block2633.1
    · exact block2634.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([16822683522901320657, 1745191866284659287, 138593016949278016, 5488121336006706, 37270720191723] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2630.2.1
    · exact block2631.2.1
    · exact block2632.2.1
    · exact block2633.2.1
    · exact block2634.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([16989488819031062737, 1771067701944209167, 140780157748037157, 5568826810781441, 37482630365345] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2630.2.2
    · exact block2631.2.2
    · exact block2632.2.2
    · exact block2633.2.2
    · exact block2634.2.2


theorem block2628 : Check 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    57101659285527746105 57853052884608827041 58616375130201054121 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([33864814180831475073, 2553206901768306630, 114968296168955449, 1552530145757814, 141863614414823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2629.1
    · exact block2635.1
    · exact block2636.1
    · exact block2637.1
    · exact block2638.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([34286667074236549497, 2589769517595736793, 116497221891035944, 1564111403518853, 140298706807328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2629.2.1
    · exact block2635.2.1
    · exact block2636.2.1
    · exact block2637.2.1
    · exact block2638.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([34715556400568479473, 2626881096666028826, 118046841371270773, 1575804575154266, 138751061806811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2629.2.2
    · exact block2635.2.2
    · exact block2636.2.2
    · exact block2637.2.2
    · exact block2638.2.2


theorem block2627 : Check 14 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    81718680925828534721 82773215867980878041 83843895825414143025 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([57101659285527746105, 2853693379155660867, 69155599727109726, 3502933211320008, 977896927664250] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2628.1
    · exact block2639.1
    · exact block2640.1
    · exact block2641.1
    · exact block2642.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([57853052884608827041, 2890329361223749336, 69683017387705947, 3435575449635296, 949828868049007] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2628.2.1
    · exact block2639.2.1
    · exact block2640.2.1
    · exact block2641.2.1
    · exact block2642.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([58616375130201054121, 2927460933790228078, 70218512494650533, 3369620691293455, 922566431141308] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2628.2.2
    · exact block2639.2.2
    · exact block2640.2.2
    · exact block2641.2.2
    · exact block2642.2.2


theorem block2574 : Check 15 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    3592723521272744793642 3619597048709192128737 3647525631839921490778 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([2658381513755562285272, 81718680925828534721, 2719276978600960485, 87908629220270089, 16022040697875861, 2177047543970805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2575.1
    · exact block2627.1
    · exact block2643.1
    · exact block2644.1
    · exact block2645.1
    · exact block2646.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([2673858134052629943367, 82773215867980878041, 2744329934012877116, 86533338277331660, 15552352912513928, 2084478782833540] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2575.2.1
    · exact block2627.2.1
    · exact block2643.2.1
    · exact block2644.2.1
    · exact block2645.2.1
    · exact block2646.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([2690207281019708018672, 83843895825414143025, 2769794740090095168, 85198836834835401, 15097861765951269, 1995846075165673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2575.2.2
    · exact block2627.2.2
    · exact block2643.2.2
    · exact block2644.2.2
    · exact block2645.2.2
    · exact block2646.2.2


theorem block2650 : Check 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    30649957776421214220 31018173024194233763 31391884718663247734 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([15302900980036794476, 1568430784659373803, 111784039706407259, 3647876643952121, 3844596824202] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2651.1
    · exact block2652.1
    · exact block2653.1
    · exact block2654.1
    · exact block2655.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([15460886692277431355, 1589790439050681132, 113363704357574381, 3692884029613329, 3851623871355] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2651.2.1
    · exact block2652.2.1
    · exact block2653.2.1
    · exact block2654.2.1
    · exact block2655.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([15621327618158247430, 1611459771892973170, 114966109924264084, 3738454642458729, 3858663762350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2651.2.2
    · exact block2652.2.2
    · exact block2653.2.2
    · exact block2654.2.2
    · exact block2655.2.2


theorem block2649 : Check 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    50055387675953876204 50670330460430039163 51294057610716039486 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([30649957776421214220, 2170396650278770013, 83589936437416449, 995793756018360, 264551413244974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2650.1
    · exact block2656.1
    · exact block2657.1
    · exact block2658.1
    · exact block2659.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([31018173024194233763, 2198373312895531597, 84547128814677672, 995957903224116, 260574288507299] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2650.2.1
    · exact block2656.2.1
    · exact block2657.2.1
    · exact block2658.2.1
    · exact block2659.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([31391884718663247734, 2226726902779987817, 85515559636147866, 996178977671854, 256656953740069] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2650.2.2
    · exact block2656.2.2
    · exact block2657.2.2
    · exact block2658.2.2
    · exact block2659.2.2


theorem block2648 : Check 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    69669943433689943388 70486836695085635931 71315270512584342966 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([50055387675953876204, 2272531423574545944, 51673036205197258, 5452473923106835, 1229520917221670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2649.1
    · exact block2660.1
    · exact block2661.1
    · exact block2662.1
    · exact block2663.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([50670330460430039163, 2298013376474828878, 51775638878833376, 5335736684094493, 1190019742121309] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2649.2.1
    · exact block2660.2.1
    · exact block2661.2.1
    · exact block2662.2.1
    · exact block2663.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([51294057610716039486, 2323806286200722449, 51884923673919112, 5221745061399659, 1151787632729757] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2649.2.2
    · exact block2660.2.2
    · exact block2661.2.2
    · exact block2662.2.2
    · exact block2663.2.2


theorem block2647 : Check 15 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    90371016999062251284 91208899464957449667 92063331894083186862 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([69669943433689943388, 2178691410040300340, 107595188762452009, 20337935511773335, 2402738648394390] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2648.1
    · exact block2664.1
    · exact block2665.1
    · exact block2666.1
    · exact block2667.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([70486836695085635931, 2190954450340079776, 105296527975539407, 19705689935262180, 2295526113115000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2648.2.1
    · exact block2664.2.1
    · exact block2665.2.1
    · exact block2666.2.1
    · exact block2667.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([71315270512584342966, 2203551234592094110, 103063383808515913, 19095022914713644, 2193097505429531] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2648.2.2
    · exact block2664.2.2
    · exact block2665.2.2
    · exact block2666.2.2
    · exact block2667.2.2


theorem block2573 : Check 16 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    4643467272759247343506 4676616412113234065263 4711070918446799808366 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([3592723521272744793642, 90371016999062251284, 2965011944049563704, 314844098162279955, 39450401176021183, 2798243338543682] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2574.1
    · exact block2647.1
    · exact block2668.1
    · exact block2669.1
    · exact block2670.1
    · exact block2671.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([3619597048709192128737, 91208899464957449667, 2934381720882460896, 305399866668784801, 37973385887040632, 2663741084467793] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2574.2.1
    · exact block2647.2.1
    · exact block2668.2.1
    · exact block2669.2.1
    · exact block2670.2.1
    · exact block2671.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([3647525631839921490778, 92063331894083186862, 2905103722236015335, 296278131971116803, 36555321173827718, 2535703906571059] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2574.2.2
    · exact block2647.2.2
    · exact block2668.2.2
    · exact block2669.2.2
    · exact block2670.2.2
    · exact block2671.2.2


theorem block2676 : Check 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    26765681396590701067 27064403830902302910 27367123686289434429 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([13723355033044049459, 1359130680452346084, 87343718803351749, 2280587389095404, 3304512274252] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2677.1
    · exact block2678.1
    · exact block2679.1
    · exact block2680.1
    · exact block2681.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([13861209960909655726, 1375889358038380756, 88429588280466808, 2303628255677416, 3298923295027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2677.2.1
    · exact block2678.2.1
    · exact block2679.2.1
    · exact block2680.2.1
    · exact block2681.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([14000974512525052725, 1392866889048460114, 89529182663105017, 2326905748808867, 3293343768540] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2677.2.2
    · exact block2678.2.2
    · exact block2679.2.2
    · exact block2680.2.2
    · exact block2681.2.2


theorem block2675 : Check 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    42260101987860786851 42732371140644744598 43210696049849196749 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([26765681396590701067, 1758293455049418208, 57894880538322359, 1006500329022169, 399237964143381] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2676.1
    · exact block2682.1
    · exact block2683.1
    · exact block2684.1
    · exact block2685.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([27064403830902302910, 1778388334222444436, 58444576667750521, 997523592910689, 391877560233228] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2676.2.1
    · exact block2682.2.1
    · exact block2683.2.1
    · exact block2684.2.1
    · exact block2685.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([27367123686289434429, 1798722947317536335, 58999870542520813, 988670198116354, 384652853703050] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2676.2.2
    · exact block2682.2.2
    · exact block2683.2.2
    · exact block2684.2.2
    · exact block2685.2.2


theorem block2674 : Check 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    57503985001925851003 58094728124864104254 58693396864123072037 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([42260101987860786851, 1739557142824448254, 44111878251727911, 7678223912821641, 1439851763607234] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2675.1
    · exact block2686.1
    · exact block2687.1
    · exact block2688.1
    · exact block2689.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([42732371140644744598, 1755909520524881738, 43865798400937681, 7501996943894674, 1389859762073240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2675.2.1
    · exact block2686.2.1
    · exact block2687.2.1
    · exact block2688.2.1
    · exact block2689.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([43210696049849196749, 1772447858912323323, 43628497280234098, 7330261010339388, 1341603494925621] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2675.2.2
    · exact block2686.2.2
    · exact block2687.2.2
    · exact block2688.2.2
    · exact block2689.2.2


theorem block2673 : Check 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    75781673012996794771 76279166712281664958 76790483198978347117 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([57503985001925851003, 1778052070467791543, 135123041723094512, 24061520039500540, 2521862794395366] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2674.1
    · exact block2690.1
    · exact block2691.1
    · exact block2692.1
    · exact block2693.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([58094728124864104254, 1779521073935020984, 131862442704869206, 23283283606264348, 2406643476254547] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2674.2.1
    · exact block2690.2.1
    · exact block2691.2.1
    · exact block2692.2.1
    · exact block2693.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([58693396864123072037, 1781324056537197540, 128696159835695281, 22532469793698129, 2296688318916743] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2674.2.2
    · exact block2690.2.2
    · exact block2691.2.2
    · exact block2692.2.2
    · exact block2693.2.2


theorem block2672 : Check 16 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
    110295789934276417155 110069645656247488406 109882824978181785645 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([75781673012996794771, 3015065692931775625, 375024023605187301, 42202849841264824, 2657726023777987] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2673.1
    · exact block2694.1
    · exact block2695.1
    · exact block2696.1
    · exact block2697.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([76279166712281664958, 2965508696395643474, 363598858738915533, 40609574436871091, 2533148817926747] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2673.2.1
    · exact block2694.2.1
    · exact block2695.2.1
    · exact block2696.2.1
    · exact block2697.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 19 1 start)))
      (fun i => ([76790483198978347117, 2917693710973816259, 352566918060934233, 39079858813404464, 2414410995096501] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2673.2.2
    · exact block2694.2.2
    · exact block2695.2.2
    · exact block2696.2.2
    · exact block2697.2.2


theorem block2572 : Check 17 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
    6063258473129197443880 6085400667589041832323 6109544216055320459384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([4643467272759247343506, 110295789934276417155, 6451171828595643711, 686106516769012047, 48147659777515237, 1440429988687427] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2573.1
    · exact block2672.1
    · exact block2698.1
    · exact block2699.1
    · exact block2700.1
    · exact block2701.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([4676616412113234065263, 110069645656247488406, 6280842517361498753, 663743790752582635, 46376273764400626, 1390408047321000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2573.2.1
    · exact block2672.2.1
    · exact block2698.2.1
    · exact block2699.2.1
    · exact block2700.2.1
    · exact block2701.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 18 1 (many cos48 48 19 1 start))
      (fun i => ([4711070918446799808366, 109882824978181785645, 6116346729162799395, 642180981800208387, 44671902163217894, 1342123222397384] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2573.2.2
    · exact block2672.2.2
    · exact block2698.2.2
    · exact block2699.2.2
    · exact block2700.2.2
    · exact block2701.2.2


theorem block2707 : Check 12 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
    22784261475457055688 23015922920768285332 23250368480585252439 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([12039438826401710248, 1138748488068140710, 66294782972435114, 1354828528897900, 25340015440264] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2708.1
    · exact block2709.1
    · exact block2710.1
    · exact block2711.1
    · exact block2712.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([12152622104214557020, 1151359706826422153, 67013123769431930, 1365770233010863, 25221501227322] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2708.2.1
    · exact block2709.2.1
    · exact block2710.2.1
    · exact block2711.2.1
    · exact block2712.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([12267217967688123239, 1164118279633154885, 67739373052182173, 1376802059959690, 25103541300493] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2708.2.2
    · exact block2709.2.2
    · exact block2710.2.2
    · exact block2711.2.2
    · exact block2712.2.2


theorem block2706 : Check 13 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
    34852374128602255944 35201421332973057524 35554500987135903087 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([22784261475457055688, 1383074843124089714, 39582062844836426, 1411212813905560, 524099364464400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2707.1
    · exact block2713.1
    · exact block2714.1
    · exact block2715.1
    · exact block2716.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([23015922920768285332, 1396975750442593751, 39871977795787467, 1392382590131130, 513043667557926] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2707.2.1
    · exact block2713.2.1
    · exact block2714.2.1
    · exact block2715.2.1
    · exact block2716.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([23250368480585252439, 1411022793588353369, 40164669583911660, 1373829651286842, 502221186797807] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2707.2.2
    · exact block2713.2.2
    · exact block2714.2.2
    · exact block2715.2.2
    · exact block2716.2.2


theorem block2705 : Check 14 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
    46783482939899638448 47188660863480824836 47599342442154401047 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([34852374128602255944, 1315373445057161167, 44576973959716220, 9778197428447476, 1585722381036541] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2706.1
    · exact block2717.1
    · exact block2718.1
    · exact block2719.1
    · exact block2720.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([35201421332973057524, 1325076047396276372, 44034130011063588, 9542628709537241, 1527994522927407] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2706.2.1
    · exact block2717.2.1
    · exact block2718.2.1
    · exact block2719.2.1
    · exact block2720.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([35554500987135903087, 1334894088325848640, 43504297101603557, 9313366444563876, 1472368234198715] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2706.2.2
    · exact block2717.2.2
    · exact block2718.2.2
    · exact block2719.2.2
    · exact block2720.2.2


theorem block2704 : Check 15 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
    63885674314690428240 64105597252372218404 64338093405258647975 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([46783482939899638448, 1533988737795696722, 163970075954270464, 26705681835415428, 2526114424339449] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2705.1
    · exact block2721.1
    · exact block2722.1
    · exact block2723.1
    · exact block2724.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([47188660863480824836, 1526980786515215662, 159838897540066078, 25824589426775438, 2410605884454274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2705.2.1
    · exact block2721.2.1
    · exact block2722.2.1
    · exact block2723.2.1
    · exact block2724.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([47599342442154401047, 1520357424585149720, 155828673562227296, 24974916748010441, 2300379062078747] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2705.2.2
    · exact block2721.2.2
    · exact block2722.2.2
    · exact block2723.2.2
    · exact block2724.2.2


theorem block2703 : Check 16 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
    100802968751987686680 100144399867308858772 99527647938639160887 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([63885674314690428240, 3174751780078983768, 421224414267263077, 42861610059361313, 2395170771969527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2704.1
    · exact block2725.1
    · exact block2726.1
    · exact block2727.1
    · exact block2728.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([64105597252372218404, 3109887107510957986, 408445040365827992, 41262794299828983, 2288460529661076] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2704.2.1
    · exact block2725.2.1
    · exact block2726.2.1
    · exact block2727.2.1
    · exact block2728.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([64338093405258647975, 3047111073721005097, 396101413496467231, 39726498381271652, 2186504468535358] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2704.2.2
    · exact block2725.2.2
    · exact block2726.2.2
    · exact block2727.2.2
    · exact block2728.2.2


theorem block2702 : Check 17 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
    175578561163082442896 172790125856387837684 170114991708729698783 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([100802968751987686680, 7021574954722760907, 714990618313473040, 44593183491872969, 1014753878086312] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2703.1
    · exact block2729.1
    · exact block2730.1
    · exact block2731.1
    · exact block2732.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([100144399867308858772, 6829713012781495707, 692299619912658399, 43033422933356622, 985092190987486] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2703.2.1
    · exact block2729.2.1
    · exact block2730.2.1
    · exact block2731.2.1
    · exact block2732.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 2 (many cos48 48 19 1 start))
      (fun i => ([99527647938639160887, 6644206648061787574, 670393665230116797, 41529433113490840, 956297527607956] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2703.2.2
    · exact block2729.2.2
    · exact block2730.2.2
    · exact block2731.2.2
    · exact block2732.2.2


theorem block2109 : Check 18 6 (many cos48 48 19 1 start)
    800273260823745193408657 850835044236535058593800 912197204116307455667861 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 6 (many cos48 48 19 1 start)
      (fun i => ([714768520977950267860225, 6063258473129197443880, 175578561163082442896, 12489054976953261764, 863564300770971769, 28227625183493986, 8842606620250] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2110.1
    · exact block2572.1
    · exact block2702.1
    · exact block2733.1
    · exact block2734.1
    · exact block2735.1
    · exact block2736.1
  · refine merge cos48 48 (charge 2240 4 2) 17 6 (many cos48 48 19 1 start)
      (fun i => ([765295741179268690195844, 6085400667589041832323, 172790125856387837684, 12129284915398280951, 838045923705996275, 27449578985116197, 8867129527829] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2110.2.1
    · exact block2572.2.1
    · exact block2702.2.1
    · exact block2733.2.1
    · exact block2734.2.1
    · exact block2735.2.1
    · exact block2736.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 6 (many cos48 48 19 1 start)
      (fun i => ([826590453169607655540353, 6109544216055320459384, 170114991708729698783, 11781224144238643247, 813330400888722867, 26693349742645135, 8891720443975] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2110.2.2
    · exact block2572.2.2
    · exact block2702.2.2
    · exact block2733.2.2
    · exact block2734.2.2
    · exact block2735.2.2
    · exact block2736.2.2


theorem block2746 : Check 9 5 (many cos48 48 19 2 start)
    543954736201639570451 546057260159752806950 548510155077145268925 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 19 2 start)
      (fun i => ([357608249424408794905, 15069776697073234389, 845966146099446633, 22298370205915795, 275005986779243, 131370847030103] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2747.1
    · exact block2748.1
    · exact block2749.1
    · exact block2750.1
    · exact block2751.1
    · exact block2752.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 19 2 start)
      (fun i => ([362199605472055160850, 14865439457620890114, 835243256446065484, 22089624032271446, 276386867725738, 132780676448465] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2747.2.1
    · exact block2748.2.1
    · exact block2749.2.1
    · exact block2750.2.1
    · exact block2751.2.1
    · exact block2752.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 19 2 start)
      (fun i => ([367105714114845740637, 14664094959866369152, 824658496440822456, 21882932684432979, 277778886323785, 134205635699919] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2747.2.2
    · exact block2748.2.2
    · exact block2749.2.2
    · exact block2750.2.2
    · exact block2751.2.2
    · exact block2752.2.2


theorem block2745 : Check 10 5 (many cos48 48 19 2 start)
    750274807290124969347 749992264161734197798 750090583607902477413 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 19 2 start)
      (fun i => ([543954736201639570451, 18457999481117085604, 505129924642135901, 15270434645612397, 3701028556312707, 536319858596828] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2746.1
    · exact block2753.1
    · exact block2754.1
    · exact block2755.1
    · exact block2756.1
    · exact block2757.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 19 2 start)
      (fun i => ([546057260159752806950, 18234771921534323248, 500900966429646534, 15413947284380246, 3757424261821541, 548012679879814] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2746.2.1
    · exact block2753.2.1
    · exact block2754.2.1
    · exact block2755.2.1
    · exact block2756.2.1
    · exact block2757.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 19 2 start)
      (fun i => ([548510155077145268925, 18014382963299351848, 496718548228951929, 15559483692074604, 3814744244486281, 559960427523189] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2746.2.2
    · exact block2753.2.2
    · exact block2754.2.2
    · exact block2755.2.2
    · exact block2756.2.2
    · exact block2757.2.2


theorem block2744 : Check 11 5 (many cos48 48 19 2 start)
    952628523322186254257 951091457368574677372 949961002779698389289 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 19 2 start)
      (fun i => ([750274807290124969347, 17455394884333500607, 525118033389235675, 75572574774537580, 9112814483621392, 631709765754190] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2745.1
    · exact block2758.1
    · exact block2759.1
    · exact block2760.1
    · exact block2761.1
    · exact block2762.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 19 2 start)
      (fun i => ([749992264161734197798, 17302122116528270303, 529221153131851552, 76806754202141287, 9298651463059189, 646670720864887] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2745.2.1
    · exact block2758.2.1
    · exact block2759.2.1
    · exact block2760.2.1
    · exact block2761.2.1
    · exact block2762.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 19 2 start)
      (fun i => ([750090583607902477413, 17150873530212874130, 533409909440256862, 78062929150446168, 9488370100118536, 661986000366243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2745.2.2
    · exact block2758.2.2
    · exact block2759.2.2
    · exact block2760.2.2
    · exact block2761.2.2
    · exact block2762.2.2


theorem block2743 : Check 12 5 (many cos48 48 19 2 start)
    1222836673115594217913 1222633174992632637008 1222885323354594578587 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 19 2 start)
      (fun i => ([952628523322186254257, 20012509092314184724, 1432498199219210116, 150770982186346751, 8929472086879223, 221704988738558] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2744.1
    · exact block2763.1
    · exact block2764.1
    · exact block2765.1
    · exact block2766.1
    · exact block2767.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 19 2 start)
      (fun i => ([951091457368574677372, 20034552179905868266, 1454688066858252948, 153422603286475578, 9095890776756361, 224800800331373] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2744.2.1
    · exact block2763.2.1
    · exact block2764.2.1
    · exact block2765.2.1
    · exact block2766.2.1
    · exact block2767.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 19 2 start)
      (fun i => ([949961002779698389289, 20059537204989358409, 1477264771208769697, 156122871254454884, 9265423767387279, 227939840763884] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2744.2.2
    · exact block2763.2.2
    · exact block2764.2.2
    · exact block2765.2.2
    · exact block2766.2.2
    · exact block2767.2.2


theorem block2768 : Check 12 4 (many cos48 48 13 1 (many cos48 48 19 2 start))
    34057896266132323704 34410989777992061549 34771262369980224322 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 19 2 start))
      (fun i => ([17692384073694615008, 1571295446880559251, 148044018444836600, 7500736834871548, 129287250079172] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2769.1
    · exact block2770.1
    · exact block2771.1
    · exact block2772.1
    · exact block2773.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 19 2 start))
      (fun i => ([17787754490171718261, 1595479113843642474, 150549345662339783, 7628983229908989, 130663613622566] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2769.2.1
    · exact block2770.2.1
    · exact block2771.2.1
    · exact block2772.2.1
    · exact block2773.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 19 2 start))
      (fun i => ([17885931434460164594, 1620069058861359670, 153098489502432766, 7759432578023067, 132054629628615] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2769.2.2
    · exact block2770.2.2
    · exact block2771.2.2
    · exact block2772.2.2
    · exact block2773.2.2


theorem block2742 : Check 13 5 (many cos48 48 19 2 start)
    1679251026094033219553 1684351259960885207698 1690007521054604393199 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 19 2 start)
      (fun i => ([1222836673115594217913, 34057896266132323704, 2598980977546943721, 145443240331826568, 2997196485282637, 28633433414980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2743.1
    · exact block2768.1
    · exact block2774.1
    · exact block2775.1
    · exact block2776.1
    · exact block2777.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 19 2 start)
      (fun i => ([1222633174992632637008, 34410989777992061549, 2638894906978547800, 147611884678239471, 3031605246710639, 28491099813575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2743.2.1
    · exact block2768.2.1
    · exact block2774.2.1
    · exact block2775.2.1
    · exact block2776.2.1
    · exact block2777.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 19 2 start)
      (fun i => ([1222885323354594578587, 34771262369980224322, 2679456832001874588, 149813503251164954, 3066415960997748, 28349473736616] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2743.2.2
    · exact block2768.2.2
    · exact block2774.2.2
    · exact block2775.2.2
    · exact block2776.2.2
    · exact block2777.2.2


theorem block2779 : Check 12 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
    32551176105889795661 32929482513134780382 33314333305946801116 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
      (fun i => ([16267362113978865717, 1607949392892066281, 134797151501528578, 5756740781577095, 54469232952924] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2780.1
    · exact block2781.1
    · exact block2782.1
    · exact block2783.1
    · exact block2784.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
      (fun i => ([16402216000207255406, 1631639716510315702, 136928149890361026, 5843614526512286, 54844914246349] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2780.2.1
    · exact block2781.2.1
    · exact block2782.2.1
    · exact block2783.2.1
    · exact block2784.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
      (fun i => ([16539736375952548444, 1655705810159836512, 139093707361542946, 5931809407873113, 55223186661891] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2780.2.2
    · exact block2781.2.2
    · exact block2782.2.2
    · exact block2783.2.2
    · exact block2784.2.2


theorem block2778 : Check 13 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
    55161351705465008549 55861154038975572438 56572292688239585908 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
      (fun i => ([32551176105889795661, 2463628984157192084, 118435152403513609, 1783700930970606, 101352427643138] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2779.1
    · exact block2785.1
    · exact block2786.1
    · exact block2787.1
    · exact block2788.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
      (fun i => ([32929482513134780382, 2498968758701621936, 120030854041133543, 1799201668055447, 100406616427327] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2779.2.1
    · exact block2785.2.1
    · exact block2786.2.1
    · exact block2787.2.1
    · exact block2788.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 19 2 start))
      (fun i => ([33314333305946801116, 2534841245184121283, 121648444023727756, 1814851567107471, 99469631431832] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2779.2.2
    · exact block2785.2.2
    · exact block2786.2.2
    · exact block2787.2.2
    · exact block2788.2.2


theorem block2741 : Check 14 5 (many cos48 48 19 2 start)
    2349870166326032454715 2363475026774644984734 2377769895596566960607 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 19 2 start)
      (fun i => ([1679251026094033219553, 55161351705465008549, 2824086803142380367, 72371081942584456, 2818332576210923, 843684067197021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2742.1
    · exact block2778.1
    · exact block2789.1
    · exact block2790.1
    · exact block2791.1
    · exact block2792.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 19 2 start)
      (fun i => ([1684351259960885207698, 55861154038975572438, 2860616481381849196, 72997668878641983, 2768453523812176, 821168016679753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2742.2.1
    · exact block2778.2.1
    · exact block2789.2.1
    · exact block2790.2.1
    · exact block2791.2.1
    · exact block2792.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 19 2 start)
      (fun i => ([1690007521054604393199, 56572292688239585908, 2897642532629364467, 73632591249404795, 2719537032716212, 799252869451534] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2742.2.2
    · exact block2778.2.2
    · exact block2789.2.2
    · exact block2790.2.2
    · exact block2791.2.2
    · exact block2792.2.2


theorem block2795 : Check 12 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
    30196257792967650019 30550456965555114647 30910078386443504457 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([15080437165256644371, 1530805132691963193, 114201886772444203, 4011560815040105, 10271097209742] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2796.1
    · exact block2797.1
    · exact block2798.1
    · exact block2799.1
    · exact block2800.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([15225659454489722431, 1551806340577796384, 115840239335481489, 4063006674886190, 10301799694208] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2796.2.1
    · exact block2797.2.1
    · exact block2798.2.1
    · exact block2799.2.1
    · exact block2800.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([15373246398263816513, 1573115116224266534, 117502578145024349, 4115120668802902, 10332593954902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2796.2.2
    · exact block2797.2.2
    · exact block2798.2.2
    · exact block2799.2.2
    · exact block2800.2.2


theorem block2794 : Check 13 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
    49761308385147370619 50367893136434831119 50983311146185483681 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([30196257792967650019, 2174443049505788662, 88836124652253475, 1062467917953684, 215014444050626] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2795.1
    · exact block2801.1
    · exact block2802.1
    · exact block2803.1
    · exact block2804.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([30550456965555114647, 2202847070053419285, 89881969262494862, 1065586795973225, 212098167583894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2795.2.1
    · exact block2801.2.1
    · exact block2802.2.1
    · exact block2803.2.1
    · exact block2804.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([30910078386443504457, 2231639436937909090, 90940391184291309, 1068760396712490, 209221445057213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2795.2.2
    · exact block2801.2.2
    · exact block2802.2.2
    · exact block2803.2.2
    · exact block2804.2.2


theorem block2793 : Check 14 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
    69812352039156718675 70633858656119496455 71467058371169444745 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([49761308385147370619, 2325148539738535119, 53541339155898370, 4598643085901503, 1106663600666133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2794.1
    · exact block2805.1
    · exact block2806.1
    · exact block2807.1
    · exact block2808.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([50367893136434831119, 2351830639295857469, 53750075922554578, 4504753555766885, 1072904336997212] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2794.2.1
    · exact block2805.2.1
    · exact block2806.2.1
    · exact block2807.2.1
    · exact block2808.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 19 2 start))
      (fun i => ([50983311146185483681, 2378841407350545367, 53964937830019328, 4412958113282763, 1040174914630365] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2794.2.2
    · exact block2805.2.2
    · exact block2806.2.2
    · exact block2807.2.2
    · exact block2808.2.2


theorem block2740 : Check 15 5 (many cos48 48 19 2 start)
    3145748782114145117905 3167963693270172866452 3191003981175574568577 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 19 2 start)
      (fun i => ([2349870166326032454715, 69812352039156718675, 2213953482517061543, 95897671944657437, 18172560376557307, 2229297192682350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2741.1
    · exact block2793.1
    · exact block2809.1
    · exact block2810.1
    · exact block2811.1
    · exact block2812.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 19 2 start)
      (fun i => ([2363475026774644984734, 70633858656119496455, 2228742060623345074, 94022380731997446, 17629227794049900, 2133400853603954] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2741.2.1
    · exact block2793.2.1
    · exact block2809.2.1
    · exact block2810.2.1
    · exact block2811.2.1
    · exact block2812.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 19 2 start)
      (fun i => ([2377769895596566960607, 71467058371169444745, 2243847852456962843, 92199430026662370, 17103765234360075, 2041629629776600] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2741.2.2
    · exact block2793.2.2
    · exact block2809.2.2
    · exact block2810.2.2
    · exact block2811.2.2
    · exact block2812.2.2


theorem block2816 : Check 12 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
    26894342667591432666 27194108764690264751 27497968053674334767 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([13720924040285678810, 1364404701372846825, 90714767616211423, 2531719412191683, 723271485703] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2817.1
    · exact block2818.1
    · exact block2819.1
    · exact block2820.1
    · exact block2821.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([13855818677459229639, 1381453801645577706, 91865832056503715, 2558379422687659, 722699019951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2817.2.1
    · exact block2818.2.1
    · exact block2819.2.1
    · exact block2820.2.1
    · exact block2821.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([13992632746373476799, 1398728898731561597, 93031757144637159, 2585324748279891, 722127007304] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2817.2.2
    · exact block2818.2.2
    · exact block2819.2.2
    · exact block2820.2.2
    · exact block2821.2.2


theorem block2815 : Check 13 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
    42817145033465762010 43298876927328739919 43786896008737928487 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([26894342667591432666, 1799806663537246961, 62036477176602075, 931316316606496, 354467700405999] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2816.1
    · exact block2822.1
    · exact block2823.1
    · exact block2824.1
    · exact block2825.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([27194108764690264751, 1820753150754626670, 62648755144328354, 924997689915984, 348306691266864] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2816.2.1
    · exact block2822.2.1
    · exact block2823.2.1
    · exact block2824.2.1
    · exact block2825.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([27497968053674334767, 1841954234360050201, 63267391250106040, 918770184778958, 342252766732531] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2816.2.2
    · exact block2822.2.2
    · exact block2823.2.2
    · exact block2824.2.2
    · exact block2825.2.2


theorem block2814 : Check 14 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
    58556393175561393106 59169469818872345535 59790755665360906351 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([42817145033465762010, 1805614187156151210, 43843932962922421, 6890244635707159, 1349526587103389] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2815.1
    · exact block2826.1
    · exact block2827.1
    · exact block2828.1
    · exact block2829.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([43298876927328739919, 1823201841993579786, 43688958628086312, 6736779068262555, 1304138646030880] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2815.2.1
    · exact block2826.2.1
    · exact block2827.2.1
    · exact block2828.2.1
    · exact block2829.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([43786896008737928487, 1840988987426235505, 43541501800854384, 6587102455024727, 1260277214487334] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2815.2.2
    · exact block2826.2.2
    · exact block2827.2.2
    · exact block2828.2.2
    · exact block2829.2.2


theorem block2813 : Check 15 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
    76707930577126764298 77258030815432251191 77821616652164034351 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([58556393175561393106, 1803670232227401729, 123585170772508186, 22423572223465424, 2411070878441708] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2814.1
    · exact block2830.1
    · exact block2831.1
    · exact block2832.1
    · exact block2833.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([59169469818872345535, 1807469981827723218, 120709625603889497, 21716164267112429, 2303304431073391] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2814.2.1
    · exact block2830.2.1
    · exact block2831.2.1
    · exact block2832.2.1
    · exact block2833.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 19 2 start))
      (fun i => ([59790755665360906351, 1811577638173280159, 117915601734916863, 21033117609331210, 2200354767517706] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2814.2.2
    · exact block2830.2.2
    · exact block2831.2.2
    · exact block2832.2.2
    · exact block2833.2.2


theorem block2739 : Check 16 5 (many cos48 48 19 2 start)
    4059395278383867136261 4084448525408416755690 4110556227209976043415 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 19 2 start)
      (fun i => ([3145748782114145117905, 76707930577126764298, 2886952161584656288, 347573348119616520, 40012789856535397, 2569156155499078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2740.1
    · exact block2813.1
    · exact block2834.1
    · exact block2835.1
    · exact block2836.1
    · exact block2837.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 19 2 start)
      (fun i => ([3167963693270172866452, 77258030815432251191, 2844194064060734012, 337195601055833566, 38533634148929125, 2450706409718799] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2740.2.1
    · exact block2813.2.1
    · exact block2834.2.1
    · exact block2835.2.1
    · exact block2836.2.1
    · exact block2837.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 19 2 start)
      (fun i => ([3191003981175574568577, 77821616652164034351, 2802970511670115394, 327168287360815323, 37112363619961508, 2337717734199034] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2740.2.2
    · exact block2813.2.2
    · exact block2834.2.2
    · exact block2835.2.2
    · exact block2836.2.2
    · exact block2837.2.2


theorem block2842 : Check 12 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
    23042169148015705153 23277772019091626911 23516243025348320883 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([12125154314696784089, 1153393464478116029, 68449017524510542, 1461416340045376, 20335876517987] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2843.1
    · exact block2844.1
    · exact block2845.1
    · exact block2846.1
    · exact block2847.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([12238948800612227879, 1166310263552249167, 69202557020625908, 1473616597300790, 20250653297414] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2843.2.1
    · exact block2844.2.1
    · exact block2845.2.1
    · exact block2846.2.1
    · exact block2847.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([12354183949110583379, 1179379790766234188, 69964526701829826, 1485920520884000, 20165787228761] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2843.2.2
    · exact block2844.2.2
    · exact block2845.2.2
    · exact block2846.2.2
    · exact block2847.2.2


theorem block2841 : Check 13 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
    35417377472305989361 35775414574406670807 36137634436494438467 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([23042169148015705153, 1416201273183215974, 41491661220373964, 1307371894891765, 497648056190300] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2842.1
    · exact block2848.1
    · exact block2849.1
    · exact block2850.1
    · exact block2851.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([23277772019091626911, 1430640852162239643, 41809042574123344, 1290626934716114, 487415895453178] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2842.2.1
    · exact block2848.2.1
    · exact block2849.2.1
    · exact block2850.2.1
    · exact block2851.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([23516243025348320883, 1445234347924941120, 42129433765304718, 1274122233819987, 477394118564738] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2842.2.2
    · exact block2848.2.2
    · exact block2849.2.2
    · exact block2850.2.2
    · exact block2851.2.2


theorem block2840 : Check 14 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
    47611127228311614849 48032573865123753455 48459667715798952739 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([35417377472305989361, 1353680733415628912, 43411530094417972, 9305508591511481, 1540680717887217] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2841.1
    · exact block2852.1
    · exact block2853.1
    · exact block2854.1
    · exact block2855.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([35775414574406670807, 1364058534686285660, 42925827506694357, 9084533409123329, 1485380248386642] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2841.2.1
    · exact block2852.2.1
    · exact block2853.2.1
    · exact block2854.2.1
    · exact block2855.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([36137634436494438467, 1374556492332848905, 42451991336222845, 8869391038914369, 1432064707944684] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2841.2.2
    · exact block2852.2.2
    · exact block2853.2.2
    · exact block2854.2.2
    · exact block2855.2.2


theorem block2839 : Check 15 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
    64543063546177203601 64797066987962793191 65063363918193868419 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([47611127228311614849, 1538085923389801861, 156655876639334953, 25869984080059626, 2479275052576685] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2840.1
    · exact block2856.1
    · exact block2857.1
    · exact block2858.1
    · exact block2859.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([48032573865123753455, 1532449320579093660, 152758087609892241, 25026044361646398, 2366939749761996] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2840.2.1
    · exact block2856.2.1
    · exact block2857.2.1
    · exact block2858.2.1
    · exact block2859.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([48459667715798952739, 1527175126397391208, 148973308034574094, 24211896534525354, 2259694330074777] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2840.2.2
    · exact block2856.2.2
    · exact block2857.2.2
    · exact block2858.2.2
    · exact block2859.2.2


theorem block2838 : Check 16 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
    100380652674816059081 99802354773011244959 99263990706495198291 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([64543063546177203601, 3087810736675401289, 406527677676859298, 41892182551754097, 2368070583430682] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2839.1
    · exact block2860.1
    · exact block2861.1
    · exact block2862.1
    · exact block2863.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([64797066987962793191, 3026864043909830235, 394299208666624956, 40343249449161291, 2263152712353102] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2839.2.1
    · exact block2860.2.1
    · exact block2861.2.1
    · exact block2862.2.1
    · exact block2863.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 19 2 start))
      (fun i => ([65063363918193868419, 2967881838911709540, 382484364677759866, 38854412273230241, 2162883249878066] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2839.2.2
    · exact block2860.2.2
    · exact block2861.2.2
    · exact block2862.2.2
    · exact block2863.2.2


theorem block2738 : Check 17 5 (many cos48 48 19 2 start)
    5394129466164106479095 5404200482734921148272 5416031081916647965309 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 19 2 start)
      (fun i => ([4059395278383867136261, 100380652674816059081, 6794743893793421687, 694981825833784293, 43836047439572095, 1014856827292922] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2739.1
    · exact block2838.1
    · exact block2864.1
    · exact block2865.1
    · exact block2866.1
    · exact block2867.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 19 2 start)
      (fun i => ([4084448525408416755690, 99802354773011244959, 6611602486107731342, 673096096065282988, 42313704576345228, 985190648513501] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2739.2.1
    · exact block2838.2.1
    · exact block2864.2.1
    · exact block2865.2.1
    · exact block2866.2.1
    · exact block2867.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 19 2 start)
      (fun i => ([4110556227209976043415, 99263990706495198291, 6434493258066755879, 651962220973114780, 40845438847773967, 956391668081377] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2739.2.2
    · exact block2838.2.2
    · exact block2864.2.2
    · exact block2865.2.2
    · exact block2866.2.2
    · exact block2867.2.2


theorem block2873 : Check 12 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
    19223977623422808705 19400971081549806418 19579888085260953784 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([10459709719963500785, 942053237360957773, 50044229592814949, 808233273672920, 57314349159595] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2874.1
    · exact block2875.1
    · exact block2876.1
    · exact block2877.1
    · exact block2878.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([10550180992875332690, 951430119826993544, 50517415452466812, 813142885531140, 56911678895338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2874.2.1
    · exact block2875.2.1
    · exact block2876.2.1
    · exact block2877.2.1
    · exact block2878.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([10641679835733081824, 960905219733040703, 50995148696546124, 818085423251547, 56511837649366] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2874.2.2
    · exact block2875.2.2
    · exact block2876.2.2
    · exact block2877.2.2
    · exact block2878.2.2


theorem block2872 : Check 13 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
    28621766430575269105 28877258764422206826 29135447051825655032 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([19223977623422808705, 1081286643065709829, 28087883651514055, 1981939422421285, 622774592060208] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2873.1
    · exact block2879.1
    · exact block2880.1
    · exact block2881.1
    · exact block2882.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([19400971081549806418, 1090843070316250740, 28222025931528301, 1952469213295119, 608467697516966] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2873.2.1
    · exact block2879.2.1
    · exact block2880.2.1
    · exact block2881.2.1
    · exact block2882.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([19579888085260953784, 1100488600932507157, 28357795052938481, 1923476445904631, 594489472823266] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2873.2.2
    · exact block2879.2.2
    · exact block2880.2.2
    · exact block2881.2.2
    · exact block2882.2.2


theorem block2871 : Check 14 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
    38316891610815972745 38585232976060954250 38857641198444010008 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([28621766430575269105, 1014379930061386666, 49483053764836853, 11435558451295508, 1659661184504349] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2872.1
    · exact block2883.1
    · exact block2884.1
    · exact block2885.1
    · exact block2886.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([28877258764422206826, 1019614345178720990, 48693085258630940, 11151856159652882, 1597875430809045] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2872.2.1
    · exact block2883.2.1
    · exact block2884.2.1
    · exact block2885.2.1
    · exact block2886.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([29135447051825655032, 1024931122419742647, 47920860330568849, 10875946312486311, 1538389832949967] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2872.2.2
    · exact block2883.2.2
    · exact block2884.2.2
    · exact block2885.2.2
    · exact block2886.2.2


theorem block2870 : Check 15 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
    55070949554739013961 55087763903023618338 55116715040577451464 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([38316891610815972745, 1412900228056660781, 188074128698576009, 28068089505012022, 2431135408971628] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2871.1
    · exact block2887.1
    · exact block2888.1
    · exact block2889.1
    · exact block2890.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([38585232976060954250, 1399721394745397610, 183296229873721009, 27140554726320597, 2322031299244993] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2871.2.1
    · exact block2887.2.1
    · exact block2888.2.1
    · exact block2889.2.1
    · exact block2890.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([38857641198444010008, 1386990773653234020, 178658050873672888, 26245914224872051, 2217823546469647] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2871.2.2
    · exact block2887.2.2
    · exact block2888.2.2
    · exact block2889.2.2
    · exact block2890.2.2


theorem block2869 : Check 16 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
    93999945114253578385 93045950546324458410 92135054642780251720 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([55070949554739013961, 3352466390139522556, 447706800932956793, 41605755080843636, 2057315838776537] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2870.1
    · exact block2891.1
    · exact block2892.1
    · exact block2893.1
    · exact block2894.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([55087763903023618338, 3277285115542769540, 434381473894505441, 40099835233183253, 1972226126793067] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2870.2.1
    · exact block2891.2.1
    · exact block2892.2.1
    · exact block2893.2.1
    · exact block2894.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([55116715040577451464, 3204409598288041485, 421499628941183183, 38650663446305469, 1890655689268561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2870.2.2
    · exact block2891.2.2
    · exact block2892.2.2
    · exact block2893.2.2
    · exact block2894.2.2


theorem block2868 : Check 17 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
    171312700747940120841 168194421429454731930 165188826252157451192 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([93999945114253578385, 7378152302051493803, 709166203710439966, 39301793976899712, 618182560202629] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2869.1
    · exact block2895.1
    · exact block2896.1
    · exact block2897.1
    · exact block2898.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([93045950546324458410, 7177531498310231601, 687578643996176673, 38020841020722279, 604033004816727] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2869.2.1
    · exact block2895.2.1
    · exact block2896.2.1
    · exact block2897.2.1
    · exact block2898.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 19 2 start))
      (fun i => ([92135054642780251720, 6983302945507492758, 666702831167052522, 36782399381861673, 590207318026459] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2869.2.2
    · exact block2895.2.2
    · exact block2896.2.2
    · exact block2897.2.2
    · exact block2898.2.2


theorem block2737 : Check 18 5 (many cos48 48 19 2 start)
    7676630486819718375241 7639726337514451859092 7606194448386521561653 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 19 2 start)
      (fun i => ([5394129466164106479095, 171312700747940120841, 12598059261886412233, 796622107665092991, 21443064052661420, 200905104182673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2738.1
    · exact block2868.1
    · exact block2899.1
    · exact block2900.1
    · exact block2901.1
    · exact block2902.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 19 2 start)
      (fun i => ([5404200482734921148272, 168194421429454731930, 12248423847417215236, 774561461757797394, 20915690697351432, 203574746339875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2738.2.1
    · exact block2868.2.1
    · exact block2899.2.1
    · exact block2900.2.1
    · exact block2901.2.1
    · exact block2902.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 19 2 start)
      (fun i => ([5416031081916647965309, 165188826252157451192, 11909612675125813515, 753148464910098580, 20401484935571959, 206279862903147] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2738.2.2
    · exact block2868.2.2
    · exact block2899.2.2
    · exact block2900.2.2
    · exact block2901.2.2
    · exact block2902.2.2


theorem block2909 : Check 12 4 (many cos48 48 19 3 start)
    15914832893412295604 16046057969966944784 16178566144978878840 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 3 start)
      (fun i => ([8939925577327086796, 760506683378641032, 36408774251388197, 483278790138867, 98646608645005] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2910.1
    · exact block2911.1
    · exact block2912.1
    · exact block2913.1
    · exact block2914.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 3 start)
      (fun i => ([9010126083024660504, 767243164053309415, 36704657351002686, 484718259234690, 97738362264651] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2910.2.1
    · exact block2911.2.1
    · exact block2912.2.1
    · exact block2913.2.1
    · exact block2914.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 3 start)
      (fun i => ([9081049094372303472, 774042307880196090, 37002989636090833, 486169395251497, 96838478173672] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2910.2.2
    · exact block2911.2.2
    · exact block2912.2.2
    · exact block2913.2.2
    · exact block2914.2.2


theorem block2908 : Check 13 4 (many cos48 48 19 3 start)
    23088889984537620556 23269214196063973376 23451299434261435640 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 3 start)
      (fun i => ([15914832893412295604, 822403182674493094, 20684246494481349, 2717738801936120, 715129512491999] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2909.1
    · exact block2915.1
    · exact block2916.1
    · exact block2917.1
    · exact block2918.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 3 start)
      (fun i => ([16046057969966944784, 828678152633466114, 20707268069879340, 2674873084360622, 697539540790976] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2909.2.1
    · exact block2915.2.1
    · exact block2916.2.1
    · exact block2917.2.1
    · exact block2918.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 3 start)
      (fun i => ([16178566144978878840, 835005045597311725, 20731609504082063, 2632755648726061, 680382227928721] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2909.2.2
    · exact block2915.2.2
    · exact block2916.2.2
    · exact block2917.2.2
    · exact block2918.2.2


theorem block2907 : Check 14 4 (many cos48 48 19 3 start)
    31239349750526237108 31397443135670143312 31558755470427140432 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 3 start)
      (fun i => ([23088889984537620556, 789123533218355359, 58104841691271644, 12990848714150600, 1703008799902189] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2908.1
    · exact block2919.1
    · exact block2920.1
    · exact block2921.1
    · exact block2922.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 3 start)
      (fun i => ([23269214196063973376, 790937565956099680, 57056754400205106, 12660795826792402, 1638802493443318] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2908.2.1
    · exact block2919.2.1
    · exact block2920.2.1
    · exact block2921.2.1
    · exact block2922.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 3 start)
      (fun i => ([23451299434261435640, 792821870932418653, 56032070464171532, 12339972112385420, 1577016873119085] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2908.2.2
    · exact block2919.2.2
    · exact block2920.2.2
    · exact block2921.2.2
    · exact block2922.2.2


theorem block2906 : Check 15 4 (many cos48 48 19 3 start)
    48340760352275620556 48188725209009352192 48049007862111702272 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 3 start)
      (fun i => ([31239349750526237108, 1381504525386700138, 212009932979345793, 28891488380598625, 2288023685770457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2907.1
    · exact block2923.1
    · exact block2924.1
    · exact block2925.1
    · exact block2926.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 3 start)
      (fun i => ([31397443135670143312, 1362851018866266293, 206637706395718605, 27942359345462871, 2188341866063759] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2907.2.1
    · exact block2923.2.1
    · exact block2924.2.1
    · exact block2925.2.1
    · exact block2926.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 3 start)
      (fun i => ([31558755470427140432, 1344725380938964296, 201421451204181374, 27026452171237905, 2093002862055096] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2907.2.2
    · exact block2923.2.2
    · exact block2924.2.2
    · exact block2925.2.2
    · exact block2926.2.2


theorem block2905 : Check 16 4 (many cos48 48 19 3 start)
    89493224183531946380 88299896815433249416 87150812608643168552 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 3 start)
      (fun i => ([48340760352275620556, 3583172933793306570, 466565313668434480, 39452690382838503, 1689171288538353] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2906.1
    · exact block2927.1
    · exact block2928.1
    · exact block2929.1
    · exact block2930.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 3 start)
      (fun i => ([48188725209009352192, 3499232368175532410, 453029131278842017, 38081301709152796, 1625740977158754] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2906.2.1
    · exact block2927.2.1
    · exact block2928.2.1
    · exact block2929.2.1
    · exact block2930.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 3 start)
      (fun i => ([48049007862111702272, 3417771003757514814, 439929454875313675, 36759209960031262, 1564692546426199] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2906.2.2
    · exact block2927.2.2
    · exact block2928.2.2
    · exact block2929.2.2
    · exact block2930.2.2


theorem block2904 : Check 17 4 (many cos48 48 19 3 start)
    168536493838853958132 165197061679681340552 161967687524554358488 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 3 start)
      (fun i => ([89493224183531946380, 7682323333795113584, 688036119552707627, 33349764825798532, 288977579410438] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2905.1
    · exact block2931.1
    · exact block2932.1
    · exact block2933.1
    · exact block2934.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 3 start)
      (fun i => ([88299896815433249416, 7477838181644588515, 668111330131772201, 32351139665860965, 284438663831207] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2905.2.1
    · exact block2931.2.1
    · exact block2932.2.1
    · exact block2933.2.1
    · exact block2934.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 3 start)
      (fun i => ([87150812608643168552, 7279595851947393793, 648807327074359129, 31382897309541385, 279971040131011] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2905.2.2
    · exact block2931.2.2
    · exact block2932.2.2
    · exact block2933.2.2
    · exact block2934.2.2


theorem block2903 : Check 18 4 (many cos48 48 19 3 start)
    286282766321330310692 279842409179263366960 273601904758742853408 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 3 start)
      (fun i => ([168536493838853958132, 12509801548431502660, 714823179762110224, 15651986038928968, 702514217997433] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2904.1
    · exact block2935.1
    · exact block2936.1
    · exact block2937.1
    · exact block2938.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 3 start)
      (fun i => ([165197061679681340552, 12178572164867845222, 696444825364726799, 15330413662521529, 720070917820783] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2904.2.1
    · exact block2935.2.1
    · exact block2936.2.1
    · exact block2937.2.1
    · exact block2938.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 3 start)
      (fun i => ([161967687524554358488, 11857040930472265264, 678565404804327887, 15015969156426740, 738066381302990] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2904.2.2
    · exact block2935.2.2
    · exact block2936.2.2
    · exact block2937.2.2
    · exact block2938.2.2


theorem block6 : Check 19 7 start
    303725583201531297498773862 524288274164438545823835490 1548374758249803078620790290 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 7 start
      (fun i => ([291787355706911162881789236, 800273260823745193408657, 7676630486819718375241, 286282766321330310692, 16081771528917438109, 578175801103018736, 23155529014607610, 7873072965161004] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block7.1
    · exact block2109.1
    · exact block2737.1
    · exact block2903.1
    · exact block2939.1
    · exact block2940.1
    · exact block2941.1
    · exact block2942.1
  · refine merge cos48 48 (charge 2240 4 2) 18 7 start
      (fun i => ([511647312078138742736018834, 850835044236535058593800, 7639726337514451859092, 279842409179263366960, 15687327221908443387, 568020847899423888, 24268460495360089, 8551113636766575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block7.2.1
    · exact block2109.2.1
    · exact block2737.2.1
    · exact block2903.2.1
    · exact block2939.2.1
    · exact block2940.2.1
    · exact block2941.2.1
    · exact block2942.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 7 start
      (fun i => ([1534879510860615608148137240, 912197204116307455667861, 7606194448386521561653, 273601904758742853408, 15303535828177513069, 558176232548969820, 25449250071202272, 9287548172418081] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block7.2.2
    · exact block2109.2.2
    · exact block2737.2.2
    · exact block2903.2.2
    · exact block2939.2.2
    · exact block2940.2.2
    · exact block2941.2.2
    · exact block2942.2.2


theorem block2954 : Check 8 6 (many cos48 48 20 1 start)
    231985443688751599026509 271927594770657797255129 320282702047141405667362 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 7 6 (many cos48 48 20 1 start)
      (fun i => ([188838722136611023863521, 3363524035781559337422, 40900197310843278431, 1684739942143271733, 236145980263678174, 21365896201314768, 1337594287620837] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2955.1
    · exact block2956.1
    · exact block2957.1
    · exact block2958.1
    · exact block2959.1
    · exact block2960.1
    · exact block2961.1
  · refine merge cos48 48 (charge 2240 4 2) 7 6 (many cos48 48 20 1 start)
      (fun i => ([224513842359773136250365, 3712118366468373560013, 42445529808823342200, 1641581636011432710, 228767328026061530, 20626379254690669, 1292803590517865] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2955.2.1
    · exact block2956.2.1
    · exact block2957.2.1
    · exact block2958.2.1
    · exact block2959.2.1
    · exact block2960.2.1
    · exact block2961.2.1
  · refine merge cos48 48 (charge 2240 4 3) 7 6 (many cos48 48 20 1 start)
      (fun i => ([268086310809487592991722, 4103133094394792533125, 44095799569092485457, 1599706354783443567, 221624776084620950, 19912494420629079, 1249512755193263] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2955.2.2
    · exact block2956.2.2
    · exact block2957.2.2
    · exact block2958.2.2
    · exact block2959.2.2
    · exact block2960.2.2
    · exact block2961.2.2


theorem block2953 : Check 9 6 (many cos48 48 20 1 start)
    267765704445269112489069 310122023589008682368545 361158883334841308303394 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 6 (many cos48 48 20 1 start)
      (fun i => ([231985443688751599026509, 2684464536916287598795, 47335138543084490889, 4098436819970682762, 285463537274667364, 11989258290131147, 233175063409909] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2954.1
    · exact block2962.1
    · exact block2963.1
    · exact block2964.1
    · exact block2965.1
    · exact block2966.1
    · exact block2967.1
  · refine merge cos48 48 (charge 2240 4 2) 8 6 (many cos48 48 20 1 start)
      (fun i => ([271927594770657797255129, 2890665899914970157592, 46679368483643967166, 3980596543331974555, 277171377173060976, 11690731327988177, 229882546576552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2954.2.1
    · exact block2962.2.1
    · exact block2963.2.1
    · exact block2964.2.1
    · exact block2965.2.1
    · exact block2966.2.1
    · exact block2967.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 6 (many cos48 48 20 1 start)
      (fun i => ([320282702047141405667362, 3118897865668820729110, 46066972556844886582, 3866226499231101574, 269121072726856155, 11399709346755352, 226636521280237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2954.2.2
    · exact block2962.2.2
    · exact block2963.2.2
    · exact block2964.2.2
    · exact block2965.2.2
    · exact block2966.2.2
    · exact block2967.2.2


theorem block2968 : Check 9 5 (many cos48 48 10 1 (many cos48 48 20 1 start))
    2544892857350600167509 2647133666391251076428 2761107350503189449512 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 10 1 (many cos48 48 20 1 start))
      (fun i => ([1910750124912295923793, 45435777056703757034, 3981439017131531260, 247554679630196030, 8991563705557768, 115678723284973] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2969.1
    · exact block2970.1
    · exact block2971.1
    · exact block2972.1
    · exact block2973.1
    · exact block2974.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 10 1 (many cos48 48 20 1 start))
      (fun i => ([2027048664751781560448, 44526074165102925462, 3871245072680204364, 240840092015661131, 8794811174021764, 114525814295475] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2969.2.1
    · exact block2970.2.1
    · exact block2971.2.1
    · exact block2972.2.1
    · exact block2973.2.1
    · exact block2974.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 10 1 (many cos48 48 20 1 start))
      (fun i => ([2154593457441722244812, 43651101083614144214, 3764159534432148370, 234308479136816326, 8602427705384137, 113384395743460] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2969.2.2
    · exact block2970.2.2
    · exact block2971.2.2
    · exact block2972.2.2
    · exact block2973.2.2
    · exact block2974.2.2


theorem block2952 : Check 10 6 (many cos48 48 20 1 start)
    303849443052887563126089 347297976502817926508085 399571602603990777159450 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 6 (many cos48 48 20 1 start)
      (fun i => ([267765704445269112489069, 2544892857350600167509, 79885790831218926104, 4489767657807251948, 138578342045725400, 1286518656333577, 128603374415722] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2953.1
    · exact block2968.1
    · exact block2975.1
    · exact block2976.1
    · exact block2977.1
    · exact block2978.1
    · exact block2979.1
  · refine merge cos48 48 (charge 2240 4 2) 9 6 (many cos48 48 20 1 start)
      (fun i => ([310122023589008682368545, 2647133666391251076428, 77944178725048941367, 4380276155447092290, 135836174484367006, 1276087809896849, 129968812682774] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2953.2.1
    · exact block2968.2.1
    · exact block2975.2.1
    · exact block2976.2.1
    · exact block2977.2.1
    · exact block2978.2.1
    · exact block2979.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 6 (many cos48 48 20 1 start)
      (fun i => ([361158883334841308303394, 2761107350503189449512, 76057744069251073394, 4273494104134370808, 133149699652965378, 1265771135531852, 131348748405042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2953.2.2
    · exact block2968.2.2
    · exact block2975.2.2
    · exact block2976.2.2
    · exact block2977.2.2
    · exact block2978.2.2
    · exact block2979.2.2


theorem block2981 : Check 9 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
    2002126136250273029479 2054252612633733884537 2112709671845907247129 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
      (fun i => ([1409310113094952879259, 43096219376702150406, 3629884010425195762, 202027089139375464, 6188691227506690, 37704435632605] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2982.1
    · exact block2983.1
    · exact block2984.1
    · exact block2985.1
    · exact block2986.1
    · exact block2987.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
      (fun i => ([1475142168638863112535, 42144456323876789281, 3535382135829771017, 197043690875313693, 6073754884960128, 37489440316651] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2982.2.1
    · exact block2983.2.1
    · exact block2984.2.1
    · exact block2985.2.1
    · exact block2986.2.1
    · exact block2987.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
      (fun i => ([1546906223410102832301, 41221550277076575154, 3443378729879064577, 192184047342276332, 5960998262802529, 37275670930354] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2982.2.2
    · exact block2983.2.2
    · exact block2984.2.2
    · exact block2985.2.2
    · exact block2986.2.2
    · exact block2987.2.2


theorem block2980 : Check 10 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
    2888800952201401899731 2920247423370977918081 2958545532711310115595 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
      (fun i => ([2002126136250273029479, 72975551174120763718, 3728305867944326600, 96447105030098228, 797703639023793, 233899956825231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2981.1
    · exact block2988.1
    · exact block2989.1
    · exact block2990.1
    · exact block2991.1
    · exact block2992.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
      (fun i => ([2054252612633733884537, 71254386963414908428, 3644902237749385032, 94792228001325764, 798514788659873, 237255310021782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2981.2.1
    · exact block2988.2.1
    · exact block2989.2.1
    · exact block2990.2.1
    · exact block2991.2.1
    · exact block2992.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 11 1 (many cos48 48 20 1 start))
      (fun i => ([2112709671845907247129, 69577510240532684641, 3563394017345322591, 93166832364843169, 799376194807214, 240658796596493] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2981.2.2
    · exact block2988.2.2
    · exact block2989.2.2
    · exact block2990.2.2
    · exact block2991.2.2
    · exact block2992.2.2


theorem block2951 : Check 11 6 (many cos48 48 20 1 start)
    344388909776962247307649 388089543159394432677913 440700318475767842994758 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 6 (many cos48 48 20 1 start)
      (fun i => ([303849443052887563126089, 2888800952201401899731, 90868648224406468099, 2568571395338785640, 39794163508109850, 6016307523938923, 925791448827488] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2952.1
    · exact block2980.1
    · exact block2993.1
    · exact block2994.1
    · exact block2995.1
    · exact block2996.1
    · exact block2997.1
  · refine merge cos48 48 (charge 2240 4 2) 10 6 (many cos48 48 20 1 start)
      (fun i => ([347297976502817926508085, 2920247423370977918081, 88897871559465807154, 2524406104191332554, 39920765407805614, 6137336361120156, 952400109392151] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2952.2.1
    · exact block2980.2.1
    · exact block2993.2.1
    · exact block2994.2.1
    · exact block2995.2.1
    · exact block2996.2.1
    · exact block2997.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 6 (many cos48 48 20 1 start)
      (fun i => ([399571602603990777159450, 2958545532711310115595, 86972014199157436082, 2481066245273469275, 40055030188827851, 6261017166873911, 979773543511314] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2952.2.2
    · exact block2980.2.2
    · exact block2993.2.2
    · exact block2994.2.2
    · exact block2995.2.2
    · exact block2996.2.2
    · exact block2997.2.2


theorem block3000 : Check 9 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
    1612375881652219596718 1638429703723803145375 1668084620248920268514 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([1079190152381229262220, 39508021785269697229, 3132654889807927800, 156098578857768360, 3891658857199536, 3025274338079] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3001.1
    · exact block3002.1
    · exact block3003.1
    · exact block3004.1
    · exact block3005.1
    · exact block3006.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([1117218311928148464985, 38638997166343569787, 3057514626790371163, 152676937061018916, 3832293045153776, 3020378447520] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3001.2.1
    · exact block3002.2.1
    · exact block3003.2.1
    · exact block3004.2.1
    · exact block3005.2.1
    · exact block3006.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([1158538531979953229264, 37792958188834664637, 2984200423332021146, 149331054565691703, 3773857329860585, 3015490480125] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3001.2.2
    · exact block3002.2.2
    · exact block3003.2.2
    · exact block3004.2.2
    · exact block3005.2.2
    · exact block3006.2.2


theorem block2999 : Check 10 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
    2370247068714421329082 2379853132514282859883 2393437553837440212740 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([1612375881652219596718, 63561451312203036494, 2929055957831194534, 62629868366775716, 910818550683937, 349396047712932] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3000.1
    · exact block3007.1
    · exact block3008.1
    · exact block3009.1
    · exact block3010.1
    · exact block3011.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([1638429703723803145375, 62159111715016090462, 2870207388277401682, 61737778314323584, 920210390666289, 355531650736024] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3000.2.1
    · exact block3007.2.1
    · exact block3008.2.1
    · exact block3009.2.1
    · exact block3010.2.1
    · exact block3011.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([1668084620248920268514, 60789570348629025117, 2812563061397712344, 60859413480571547, 929722099000135, 361774998608273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3000.2.2
    · exact block3007.2.2
    · exact block3008.2.2
    · exact block3009.2.2
    · exact block3010.2.2
    · exact block3011.2.2


theorem block2998 : Check 11 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
    3195923384924725190480 3189693251902503104683 3187769113286919353080 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([2370247068714421329082, 74723046352258460491, 1862236113490174593, 41119877545681734, 7927058386687418, 1020414797585644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2999.1
    · exact block3012.1
    · exact block3013.1
    · exact block3014.1
    · exact block3015.1
    · exact block3016.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([2379853132514282859883, 73240502405362773832, 1835641957320615516, 41598970056377386, 8098252096907919, 1051227172033170] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2999.2.1
    · exact block3012.2.1
    · exact block3013.2.1
    · exact block3014.2.1
    · exact block3015.2.1
    · exact block3016.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 12 1 (many cos48 48 20 1 start))
      (fun i => ([2393437553837440212740, 71788735778865460966, 1809513969634869829, 42088919463816292, 8273428497134533, 1082969954802235] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2999.2.2
    · exact block3012.2.2
    · exact block3013.2.2
    · exact block3014.2.2
    · exact block3015.2.2
    · exact block3016.2.2


theorem block2950 : Check 12 6 (many cos48 48 20 1 start)
    387355456211917133350689 430913897174762040580837 483435618844941376706670 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 6 (many cos48 48 20 1 start)
      (fun i => ([344388909776962247307649, 3195923384924725190480, 72132905369745891136, 1552138348866007736, 149258001506650302, 16975414138270913, 1064968417577556] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2951.1
    · exact block2998.1
    · exact block3017.1
    · exact block3018.1
    · exact block3019.1
    · exact block3020.1
    · exact block3021.1
  · refine merge cos48 48 (charge 2240 4 2) 11 6 (many cos48 48 20 1 start)
      (fun i => ([388089543159394432677913, 3189693251902503104683, 70977139945829711234, 1558599355817236409, 152556597479358785, 17431532623181932, 1097831223954811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2951.2.1
    · exact block2998.2.1
    · exact block3017.2.1
    · exact block3018.2.1
    · exact block3019.2.1
    · exact block3020.2.1
    · exact block3021.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 6 (many cos48 48 20 1 start)
      (fun i => ([440700318475767842994758, 3187769113286919353080, 69844317690616230562, 1565489675234301808, 155934683291366155, 17900244515614238, 1131708111149079] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2951.2.2
    · exact block2998.2.2
    · exact block3017.2.2
    · exact block3018.2.2
    · exact block3019.2.2
    · exact block3020.2.2
    · exact block3021.2.2


theorem block3025 : Check 9 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
    1315096493934951643214 1328246568301185986694 1343562648346756720879 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([853214801931259255108, 34892439798678159909, 2588842105021240699, 115306429925494355, 2236796540287217, 4740587457353] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3026.1
    · exact block3027.1
    · exact block3028.1
    · exact block3029.1
    · exact block3030.1
    · exact block3031.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([876077628409257020692, 34164091171531658085, 2532577104172189014, 113100312988809887, 2209587048760592, 4750209974571] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3026.2.1
    · exact block3027.2.1
    · exact block3028.2.1
    · exact block3029.2.1
    · exact block3030.2.1
    · exact block3031.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([900881070331317081897, 33452985821567535239, 2477549725550754736, 110937012642751448, 2182718138115278, 4759852023721] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3026.2.2
    · exact block3027.2.2
    · exact block3028.2.2
    · exact block3029.2.2
    · exact block3030.2.2
    · exact block3031.2.2


theorem block3024 : Check 10 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
    1937963580916995126774 1938793798175109332626 1942045525938013147441 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([1315096493934951643214, 53148382377794019184, 2202894609700347283, 39207076096817120, 1454387844590169, 455053149275540] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3025.1
    · exact block3032.1
    · exact block3033.1
    · exact block3034.1
    · exact block3035.1
    · exact block3036.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([1328246568301185986694, 52075905045204683770, 2163816432600815345, 38784446083705470, 1473906822510108, 464183917082756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3025.2.1
    · exact block3032.2.1
    · exact block3033.2.1
    · exact block3034.2.1
    · exact block3035.2.1
    · exact block3036.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([1343562648346756720879, 51026090759410702977, 2125447639367868557, 38367697748462746, 1493708373457791, 473497896281611] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3025.2.2
    · exact block3032.2.2
    · exact block3033.2.2
    · exact block3034.2.2
    · exact block3035.2.2
    · exact block3036.2.2

end C710.BallCount.Grid.Fast.Ball7
