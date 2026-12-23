module

public import Insertion.Checked7.Part03

@[expose] public section

namespace C710.BallCount.Grid.Fast.Ball7
open Finset

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem block4502 : Check 10 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    713419755191125883999 713224707891131286115 713377068848811667642 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([518601562745434997915, 17442203638455932546, 472675892329442746, 14832877522715263, 3577207441883601, 509799087060677] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4503.1
    · exact block4510.1
    · exact block4511.1
    · exact block4512.1
    · exact block4513.1
    · exact block4514.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([520594852623770513899, 17236994997885357744, 468875331707506695, 14972326651210938, 3630570606180504, 520632487987863] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4503.2.1
    · exact block4510.2.1
    · exact block4511.2.1
    · exact block4512.2.1
    · exact block4513.2.1
    · exact block4514.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([522908271314872990740, 17034327312878097591, 465115809716119098, 15113682943074647, 3684788822415362, 531696102304261] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4503.2.2
    · exact block4510.2.2
    · exact block4511.2.2
    · exact block4512.2.2
    · exact block4513.2.2
    · exact block4514.2.2


theorem block4501 : Check 11 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    904534658368713549199 903207446183151321425 902250724588050530764 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([713419755191125883999, 16457979705735509724, 501457995382088149, 72168439715264499, 8559188308948810, 580501969124290] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4502.1
    · exact block4515.1
    · exact block4516.1
    · exact block4517.1
    · exact block4518.1
    · exact block4519.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([713224707891131286115, 16318526635474043691, 505379258629870666, 73313290885161796, 8728009107938043, 593674769899520] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4502.2.1
    · exact block4515.2.1
    · exact block4516.2.1
    · exact block4517.2.1
    · exact block4518.2.1
    · exact block4519.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([713377068848811667642, 16180882400555071657, 509378733163804979, 74477934442929047, 8900237050667643, 607146489006631] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4502.2.2
    · exact block4515.2.2
    · exact block4516.2.2
    · exact block4517.2.2
    · exact block4518.2.2
    · exact block4519.2.2


theorem block4500 : Check 12 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    1160095729907798903873 1160007643946762401011 1160333622424677134962 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([904534658368713549199, 18946456208512112665, 1355491729555006133, 140305878660946265, 8080443179544712, 185453891397017] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4501.1
    · exact block4520.1
    · exact block4521.1
    · exact block4522.1
    · exact block4523.1
    · exact block4524.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([903207446183151321425, 18969019249830205485, 1375797964727837936, 142677294737020972, 8223660337426134, 187820944991838] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4501.2.1
    · exact block4520.2.1
    · exact block4521.2.1
    · exact block4522.2.1
    · exact block4523.2.1
    · exact block4524.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([902250724588050530764, 18994219410053506103, 1396445631553244286, 145090467189679668, 8369426450586777, 190218210639254] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4501.2.2
    · exact block4520.2.2
    · exact block4521.2.2
    · exact block4522.2.2
    · exact block4523.2.2
    · exact block4524.2.2


theorem block4525 : Check 12 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    32058341977309480922 32378947504075842239 32705830892896936614 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([16746807835961502730, 1477105152297848518, 136618058846261260, 6694592221414053, 102034973104382] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4526.1
    · exact block4527.1
    · exact block4528.1
    · exact block4529.1
    · exact block4530.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([16835493145777341631, 1499018297028504136, 138832052962365892, 6802835021030613, 102999393794156] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4526.2.1
    · exact block4527.2.1
    · exact block4528.2.1
    · exact block4529.2.1
    · exact block4530.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([16926677340589202806, 1521285639436938135, 141083086709933737, 6912837152903277, 103972930057136] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4526.2.2
    · exact block4527.2.2
    · exact block4528.2.2
    · exact block4529.2.2
    · exact block4530.2.2


theorem block4499 : Check 13 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    1587544368217905932669 1592227287456761338361 1597411183576809652046 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([1160095729907798903873, 32058341977309480922, 2405253908035807429, 130672293782081769, 2499292254101396, 41729146414663] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4500.1
    · exact block4525.1
    · exact block4531.1
    · exact block4532.1
    · exact block4533.1
    · exact block4534.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([1160007643946762401011, 32378947504075842239, 2440629024713859862, 132520305410700154, 2525696553554690, 41478860804155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4500.2.1
    · exact block4525.2.1
    · exact block4531.2.1
    · exact block4532.2.1
    · exact block4533.2.1
    · exact block4534.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([1160333622424677134962, 32705830892896936614, 2476553613896029398, 134394967951656473, 2552385859319458, 41230076371892] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4500.2.2
    · exact block4525.2.2
    · exact block4531.2.2
    · exact block4532.2.2
    · exact block4533.2.2
    · exact block4534.2.2


theorem block4536 : Check 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    30469740392244655872 30809564203751149943 31155039769190788248 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([15356266225681268456, 1499480400061391719, 123149013937182994, 5045337729006244, 37739015728875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4537.1
    · exact block4538.1
    · exact block4539.1
    · exact block4540.1
    · exact block4541.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([15479469545863261119, 1520702530605968090, 125005337479561561, 5116844522407989, 37955550850687] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4537.2.1
    · exact block4538.2.1
    · exact block4539.2.1
    · exact block4540.2.1
    · exact block4541.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([15605020587810714888, 1542247529491100434, 126890342126187600, 5189373786518533, 38173328385902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4537.2.2
    · exact block4538.2.2
    · exact block4539.2.2
    · exact block4540.2.2
    · exact block4541.2.2


theorem block4535 : Check 13 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    51114493075026393824 51734139962195605079 52363414359525252504 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([30469740392244655872, 2259637927635285606, 104949233594803838, 1465739606436841, 122749251136380] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4536.1
    · exact block4542.1
    · exact block4543.1
    · exact block4544.1
    · exact block4545.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([30809564203751149943, 2290572015396871999, 106283530108095135, 1476596406182691, 121489229834362] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4536.2.1
    · exact block4542.2.1
    · exact block4543.2.1
    · exact block4544.2.1
    · exact block4545.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([31155039769190788248, 2321950807424441380, 107635106842421162, 1487552888699060, 120242142653463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4536.2.2
    · exact block4542.2.2
    · exact block4543.2.2
    · exact block4544.2.2
    · exact block4545.2.2


theorem block4498 : Check 14 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    2205796655565440923861 2217955921276347673471 2230729206045745309982 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([1587544368217905932669, 51114493075026393824, 2544496233950183213, 63169398802808132, 3076595381755399, 869615765582561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4499.1
    · exact block4535.1
    · exact block4546.1
    · exact block4547.1
    · exact block4548.1
    · exact block4549.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([1592227287456761338361, 51734139962195605079, 2575686345668306198, 63638098755370363, 3020732462329542, 846058546313875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4499.2.1
    · exact block4535.2.1
    · exact block4546.2.1
    · exact block4547.2.1
    · exact block4548.2.1
    · exact block4549.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([1597411183576809652046, 52363414359525252504, 2607279604806680918, 64113459381476968, 2965968346655307, 823139473916068] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4499.2.2
    · exact block4535.2.2
    · exact block4546.2.2
    · exact block4547.2.2
    · exact block4548.2.2
    · exact block4549.2.2


theorem block4552 : Check 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    28059670694988334603 28374127507079512733 28693200017222000816 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([14159817259295390771, 1414439969946932773, 103100924160132726, 3432673331108375, 4121854926764] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4553.1
    · exact block4554.1
    · exact block4555.1
    · exact block4556.1
    · exact block4557.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([14290725044660267773, 1433009829979312544, 104504161399170702, 3473683578436456, 4129655917573] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4553.2.1
    · exact block4554.2.1
    · exact block4555.2.1
    · exact block4556.2.1
    · exact block4557.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([14423685858622428368, 1451839593546646550, 105926879623947172, 3515190615778384, 4137471672477] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4553.2.2
    · exact block4554.2.2
    · exact block4555.2.2
    · exact block4556.2.2
    · exact block4557.2.2


theorem block4551 : Check 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    45740813477464486955 46271748456120269205 46810079581800273768 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([28059670694988334603, 1973552511270850794, 77462522622198552, 929852620482076, 241679095072145] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4552.1
    · exact block4558.1
    · exact block4559.1
    · exact block4560.1
    · exact block4561.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([28374127507079512733, 1998056015681235867, 78316402587777102, 930246160800215, 238205271163263] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4552.2.1
    · exact block4558.2.1
    · exact block4559.2.1
    · exact block4560.2.1
    · exact block4561.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([28693200017222000816, 2022877825983499006, 79179934556480707, 930688290349292, 234781378972912] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4552.2.2
    · exact block4558.2.2
    · exact block4559.2.2
    · exact block4560.2.2
    · exact block4561.2.2


theorem block4550 : Check 14 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    63645136856341342211 64353417730640683109 65071420632475440840 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([45740813477464486955, 2072884639792282990, 47685039023756347, 4963851667376715, 1122629413274008] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4551.1
    · exact block4562.1
    · exact block4563.1
    · exact block4564.1
    · exact block4565.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([46271748456120269205, 2095240644089236918, 47781236375578776, 4862006128469950, 1088140792599346] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4551.2.1
    · exact block4562.2.1
    · exact block4563.2.1
    · exact block4564.2.1
    · exact block4565.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([46810079581800273768, 2117859180728929487, 47883069620821393, 4762454582377001, 1054711706747107] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4551.2.2
    · exact block4562.2.2
    · exact block4563.2.2
    · exact block4564.2.2
    · exact block4565.2.2


theorem block4497 : Check 15 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    2931047478434504868867 2950515607671350183001 2970712026203115552550 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([2205796655565440923861, 63645136856341342211, 1986138680878549608, 97677600354305135, 18383751657400368, 2156215924128073] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4498.1
    · exact block4550.1
    · exact block4566.1
    · exact block4567.1
    · exact block4568.1
    · exact block4569.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([2217955921276347673471, 64353417730640683109, 1996927548223803533, 95689577722455623, 17839526522375319, 2064963126783180] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4498.2.1
    · exact block4550.2.1
    · exact block4566.2.1
    · exact block4567.2.1
    · exact block4568.2.1
    · exact block4569.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([2230729206045745309982, 65071420632475440840, 2007995880503958677, 93755717469790839, 17312986297353250, 1977572221436249] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4498.2.2
    · exact block4550.2.2
    · exact block4566.2.2
    · exact block4567.2.2
    · exact block4568.2.2
    · exact block4569.2.2


theorem block4573 : Check 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    24781301923454239082 25044056195250720990 25310240422272050330 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([12791620475307710146, 1247944722171648194, 80783807966072899, 2101637860286246, 3741753652121] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4574.1
    · exact block4575.1
    · exact block4576.1
    · exact block4577.1
    · exact block4578.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([12911628315588767262, 1262805260613912487, 81750854116437229, 2122047988735995, 3735019788031] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4574.2.1
    · exact block4575.2.1
    · exact block4576.2.1
    · exact block4577.2.1
    · exact block4578.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([13033277014123991138, 1277853299847234120, 82729677090147131, 2142659576186686, 3728298042571] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4574.2.2
    · exact block4575.2.2
    · exact block4576.2.2
    · exact block4577.2.2
    · exact block4578.2.2


theorem block4572 : Check 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    39010536964678404578 39426713613310578526 39848075163675382034 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([24781301923454239082, 1614373295016481385, 53224530515800106, 960723340401176, 382300113767140] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4573.1
    · exact block4579.1
    · exact block4580.1
    · exact block4581.1
    · exact block4582.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([25044056195250720990, 1632148268169270024, 53708265156171040, 952077537613785, 375401734621954] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4573.2.1
    · exact block4579.2.1
    · exact block4580.2.1
    · exact block4581.2.1
    · exact block4582.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([25310240422272050330, 1650127676476685431, 54196741252131974, 943546694262253, 368627832643049] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4573.2.2
    · exact block4579.2.2
    · exact block4580.2.2
    · exact block4581.2.2
    · exact block4582.2.2


theorem block4571 : Check 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    53003506590604127242 53522747862506636318 54048780165231708826 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([39010536964678404578, 1593766453650264066, 41167438235432433, 7288088756944984, 1350039928187016] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4572.1
    · exact block4583.1
    · exact block4584.1
    · exact block4585.1
    · exact block4586.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([39426713613310578526, 1608107676106433852, 40928135444950460, 7125736559604427, 1304626234902142] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4572.2.1
    · exact block4583.2.1
    · exact block4584.2.1
    · exact block4585.2.1
    · exact block4586.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([39848075163675382034, 1622606908007498803, 40696711845103208, 6967400311553718, 1260740202758775] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4572.2.2
    · exact block4583.2.2
    · exact block4584.2.2
    · exact block4585.2.2
    · exact block4586.2.2


theorem block4570 : Check 15 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    69903835557134865426 70334582002644774222 70777269006783108338 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([53003506590604127242, 1637468671307667524, 126983327960188553, 22378298505447782, 2304635803158981] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4571.1
    · exact block4587.1
    · exact block4588.1
    · exact block4589.1
    · exact block4590.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([53522747862506636318, 1638289776068700833, 124018207243001191, 21681780159946333, 2203874539888750] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4571.2.1
    · exact block4587.2.1
    · exact block4588.2.1
    · exact block4589.2.1
    · exact block4590.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([54048780165231708826, 1639403212083754094, 121135805986079933, 21008859451927963, 2107518672109597] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4571.2.2
    · exact block4587.2.2
    · exact block4588.2.2
    · exact block4589.2.2
    · exact block4590.2.2


theorem block4496 : Check 16 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    3772759207451252784191 3793822197225200630981 3815823846129143167834 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([2931047478434504868867, 69903835557134865426, 2795887287783451939, 346332766554241915, 38215607283866118, 2312875844141902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4497.1
    · exact block4570.1
    · exact block4591.1
    · exact block4592.1
    · exact block4593.1
    · exact block4594.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([2950515607671350183001, 70334582002644774222, 2751077151159695962, 336240216579988260, 36846195834644375, 2211577745133015] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4497.2.1
    · exact block4570.2.1
    · exact block4591.2.1
    · exact block4592.2.1
    · exact block4593.2.1
    · exact block4594.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([2970712026203115552550, 70777269006783108338, 2707770623113891614, 326479370847401631, 35528554324678118, 2114716246077732] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4497.2.2
    · exact block4570.2.2
    · exact block4591.2.2
    · exact block4592.2.2
    · exact block4593.2.2
    · exact block4594.2.2


theorem block4599 : Check 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    21045190699976924538 21248975784668726500 21455125884543489940 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([11216023070092244874, 1043752746274109986, 60045765014400368, 1173965436612848, 30025335911238] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4600.1
    · exact block4601.1
    · exact block4602.1
    · exact block4603.1
    · exact block4604.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([11315922915237828012, 1054843477422994808, 60665706128497563, 1182816963757233, 29872507672941] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4600.2.1
    · exact block4601.2.1
    · exact block4602.2.1
    · exact block4603.2.1
    · exact block4604.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([11417034990823462756, 1066058515118214644, 61292152765497226, 1191736846410917, 29720457326704] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4600.2.2
    · exact block4601.2.2
    · exact block4602.2.2
    · exact block4603.2.2
    · exact block4604.2.2


theorem block4598 : Check 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    31983085638223585474 32288029078368757924 32596372035471963948 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([21045190699976924538, 1254620426424239222, 35252580360293849, 1453517586373042, 522314715109840] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4599.1
    · exact block4605.1
    · exact block4606.1
    · exact block4607.1
    · exact block4608.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([21248975784668726500, 1266656757510780201, 35488872412567953, 1433914120823199, 511315240363536] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4599.2.1
    · exact block4605.2.1
    · exact block4606.2.1
    · exact block4607.2.1
    · exact block4608.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([21455125884543489940, 1278814046876067211, 35727409672705562, 1414599540673240, 500547404591197] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4599.2.2
    · exact block4605.2.2
    · exact block4606.2.2
    · exact block4607.2.2
    · exact block4608.2.2


theorem block4597 : Check 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    42853039372519930842 43201039259653784980 43553744614697287772 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([31983085638223585474, 1187364238634810865, 43241394308249980, 9653193409204395, 1521510795332393] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4598.1
    · exact block4609.1
    · exact block4610.1
    · exact block4611.1
    · exact block4612.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([32288029078368757924, 1195434291659301934, 42686300736961818, 9424653180016936, 1467233035186625] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4598.2.1
    · exact block4609.2.1
    · exact block4610.2.1
    · exact block4611.2.1
    · exact block4612.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([32596372035471963948, 1203601571996487975, 42143910559820659, 9202121402862610, 1414891557882543] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4598.2.2
    · exact block4609.2.2
    · exact block4610.2.2
    · exact block4611.2.2
    · exact block4612.2.2


theorem block4596 : Check 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    58978876828939495338 59142426192213589412 59317221689780973820 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([42853039372519930842, 1428582240805907574, 160186085389387376, 25477871645747732, 2338849247692466] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4597.1
    · exact block4613.1
    · exact block4614.1
    · exact block4615.1
    · exact block4616.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([43201039259653784980, 1420817099123125716, 156246242931633274, 24661458201543514, 2235852922887980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4597.2.1
    · exact block4613.2.1
    · exact block4614.2.1
    · exact block4615.2.1
    · exact block4616.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([43553744614697287772, 1413410899680536770, 152418629295073754, 23873265572047765, 2137392265755832] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4597.2.2
    · exact block4613.2.2
    · exact block4614.2.2
    · exact block4615.2.2
    · exact block4616.2.2


theorem block4595 : Check 16 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
    94143295097885082538 93487300400596699084 92868692185991368052 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([58978876828939495338, 3032262842920207307, 400428049385672325, 39459997332414274, 2082651605658511] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4596.1
    · exact block4617.1
    · exact block4618.1
    · exact block4619.1
    · exact block4620.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([59142426192213589412, 2970723482059200715, 388725590116971668, 38054257669417521, 1995996480051453] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4596.2.1
    · exact block4617.2.1
    · exact block4618.2.1
    · exact block4619.2.1
    · exact block4620.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 21 1 start)))
      (fun i => ([59317221689780973820, 2911084441895404704, 377406645261376583, 36700885132957188, 1912946907468037] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4596.2.2
    · exact block4617.2.2
    · exact block4618.2.2
    · exact block4619.2.2
    · exact block4620.2.2


theorem block4495 : Check 17 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    5035455950062486402067 5041279778749345685413 5048692660313634595298 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([3772759207451252784191, 94143295097885082538, 6637365747074006410, 657997875441635278, 38829153741295502, 718731712127303] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4496.1
    · exact block4595.1
    · exact block4621.1
    · exact block4622.1
    · exact block4623.1
    · exact block4624.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([3793822197225200630981, 93487300400596699084, 6462559850465304207, 638181770209163836, 37565119846035467, 701009223435971] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4496.2.1
    · exact block4595.2.1
    · exact block4621.2.1
    · exact block4622.2.1
    · exact block4623.2.1
    · exact block4624.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([3815823846129143167834, 92868692185991368052, 6293285371317689304, 619014396465597780, 36343082438410044, 683723735923402] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4496.2.2
    · exact block4595.2.2
    · exact block4621.2.2
    · exact block4622.2.2
    · exact block4623.2.2
    · exact block4624.2.2


theorem block4630 : Check 12 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
    17413300923295400300 17564435478648260260 17717132517231988547 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([9604648697296436100, 843670547996675145, 43236493539744078, 640001855605724, 70746105770125] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4631.1
    · exact block4632.1
    · exact block4633.1
    · exact block4634.1
    · exact block4635.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([9683065442852809068, 851605261769837726, 43617593299624561, 643206149018141, 70194104823713] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4631.2.1
    · exact block4632.2.1
    · exact block4633.2.1
    · exact block4634.2.1
    · exact block4635.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([9762334161533875571, 859618450290149790, 44002109345077502, 646430828770729, 69646410899455] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4631.2.2
    · exact block4632.2.2
    · exact block4633.2.2
    · exact block4634.2.2
    · exact block4635.2.2


theorem block4629 : Check 13 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
    25645038317196897644 25859429225650969852 26075987178036127075 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([17413300923295400300, 946719626575657265, 24068595144170669, 2190132525299054, 640616064160840] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4630.1
    · exact block4636.1
    · exact block4637.1
    · exact block4638.1
    · exact block4639.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([17564435478648260260, 954539080389276169, 24151683579307882, 2157175588034640, 625692448000162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4630.2.1
    · exact block4636.2.1
    · exact block4637.2.1
    · exact block4638.2.1
    · exact block4639.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([17717132517231988547, 962427189264956973, 24236120550532499, 2124762176836110, 611116488309203] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4630.2.2
    · exact block4636.2.2
    · exact block4637.2.2
    · exact block4638.2.2
    · exact block4639.2.2


theorem block4628 : Check 14 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
    34391617343263862580 34604566426800271588 34820986028199198691 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([25645038317196897644, 890860231149871948, 50860671962357957, 11660675122380760, 1618715365950879] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4629.1
    · exact block4640.1
    · exact block4641.1
    · exact block4642.1
    · exact block4643.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([25859429225650969852, 894493504366101448, 50012283993577227, 11373354481719801, 1559187934975192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4629.2.1
    · exact block4640.2.1
    · exact block4641.2.1
    · exact block4642.2.1
    · exact block4643.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([26075987178036127075, 898198087202669021, 49182551037469321, 11093854191388952, 1501849594875580] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4629.2.2
    · exact block4640.2.2
    · exact block4641.2.2
    · exact block4642.2.2
    · exact block4643.2.2


theorem block4627 : Check 15 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
    50639814757479880292 50592379116430247436 50556283934915395595 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([34391617343263862580, 1346559404891625597, 190277004092605143, 27278766149230607, 2259597505319380] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4628.1
    · exact block4644.1
    · exact block4645.1
    · exact block4646.1
    · exact block4647.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([34604566426800271588, 1331959192765718480, 185534196984635507, 26397823627789013, 2161753986482964] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4628.2.1
    · exact block4644.2.1
    · exact block4645.2.1
    · exact block4646.2.1
    · exact block4647.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([34820986028199198691, 1317805359649131266, 180927109895957447, 25547313640822813, 2068147219614877] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4628.2.2
    · exact block4644.2.2
    · exact block4645.2.2
    · exact block4646.2.2
    · exact block4647.2.2


theorem block4626 : Check 16 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
    88801785418825740172 87816867631877546260 86872037387660421163 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([50639814757479880292, 3306286242220200682, 435379154368823623, 38578105380793165, 1755102909194137] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4627.1
    · exact block4648.1
    · exact block4649.1
    · exact block4650.1
    · exact block4651.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([50592379116430247436, 3232166140193206133, 422849735476635572, 37242455594397610, 1687947715104532] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4627.2.1
    · exact block4648.2.1
    · exact block4649.2.1
    · exact block4650.2.1
    · exact block4651.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([50556283934915395595, 3160236681076409915, 410722214250752199, 35954783406914749, 1623362068401344] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4627.2.2
    · exact block4648.2.2
    · exact block4649.2.2
    · exact block4650.2.2
    · exact block4651.2.2


theorem block4625 : Check 17 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
    162997926534637889964 160015528832586256468 157134494005594907315 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([88801785418825740172, 7154018208299156971, 661376076995547641, 33907391177415169, 370817740529077] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4626.1
    · exact block4652.1
    · exact block4653.1
    · exact block4654.1
    · exact block4655.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([87816867631877546260, 6965848464473611518, 642242420027486282, 32882117934005259, 364226898248688] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4626.2.1
    · exact block4652.2.1
    · exact block4653.2.1
    · exact block4654.2.1
    · exact block4655.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 2 (many cos48 48 21 1 start))
      (fun i => ([86872037387660421163, 6783419630265530964, 623706144557809775, 31888376725555113, 357753200315014] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4626.2.2
    · exact block4652.2.2
    · exact block4653.2.2
    · exact block4654.2.2
    · exact block4655.2.2


theorem block4032 : Check 18 6 (many cos48 48 21 1 start)
    678348439310046509074329 718452533910941918895045 766558405403973913986394 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 6 (many cos48 48 21 1 start)
      (fun i => ([606073254259265274730021, 5035455950062486402067, 162997926534637889964, 11858466550741960732, 705294712490021340, 16565443966480117, 501774925642195] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4033.1
    · exact block4495.1
    · exact block4625.1
    · exact block4656.1
    · exact block4657.1
    · exact block4658.1
    · exact block4659.1
  · refine merge cos48 48 (charge 2240 4 2) 17 6 (many cos48 48 21 1 start)
      (fun i => ([646340957816887636773817, 5041279778749345685413, 160015528832586256468, 11545275556995985018, 687075595288590290, 16208315347081104, 512352682807246] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4033.2.1
    · exact block4495.2.1
    · exact block4625.2.1
    · exact block4656.2.1
    · exact block4657.2.1
    · exact block4658.2.1
    · exact block4659.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 6 (many cos48 48 21 1 start)
      (fun i => ([694583696858877756754478, 5048692660313634595298, 157134494005594907315, 11241271553600259711, 669354529459514260, 15859185058539826, 523153426297292] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4033.2.2
    · exact block4495.2.2
    · exact block4625.2.2
    · exact block4656.2.2
    · exact block4657.2.2
    · exact block4658.2.2
    · exact block4659.2.2


theorem block4669 : Check 9 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    462229398270788385596 463997881519341167186 466024847024631511308 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([306974417519630506368, 12658168361481993854, 682836700632060838, 16660004034108460, 284402873292066, 133642451983284] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4670.1
    · exact block4671.1
    · exact block4672.1
    · exact block4673.1
    · exact block4674.1
    · exact block4675.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([310636514640977259972, 12501163365564867703, 675014895242249961, 16523980361640271, 286201672101419, 135089072684267] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4670.2.1
    · exact block4671.2.1
    · exact block4672.2.1
    · exact block4673.2.1
    · exact block4674.2.1
    · exact block4675.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([314532308555079096972, 12346262518017989804, 667284264044109161, 16389149530753748, 288014023381164, 136551352417403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4670.2.2
    · exact block4671.2.2
    · exact block4672.2.2
    · exact block4673.2.2
    · exact block4674.2.2
    · exact block4675.2.2


theorem block4668 : Check 10 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    630375471230237863324 630393577521396536474 630690741140043231308 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([462229398270788385596, 15085310019930977092, 395638487881546611, 14674921071446076, 3479839912816068, 470386441777214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4669.1
    · exact block4676.1
    · exact block4677.1
    · exact block4678.1
    · exact block4679.1
    · exact block4680.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([463997881519341167186, 14919860511975293708, 392845586010588918, 14818520974636994, 3530328381431914, 479984168542589] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4669.2.1
    · exact block4676.2.1
    · exact block4677.2.1
    · exact block4678.2.1
    · exact block4679.2.1
    · exact block4680.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([466024847024631511308, 14756328558089998320, 390082243694413462, 14963973623613891, 3581600119957846, 489777726545605] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4669.2.2
    · exact block4676.2.2
    · exact block4677.2.2
    · exact block4678.2.2
    · exact block4679.2.2
    · exact block4680.2.2


theorem block4667 : Check 11 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    796589197377988609542 795787800974515301910 795283483585743288314 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([630375471230237863324, 14149906764917202737, 465793391883649094, 68160558164425155, 7679940285084288, 490092102249989] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4668.1
    · exact block4681.1
    · exact block4682.1
    · exact block4683.1
    · exact block4684.1
    · exact block4685.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([630393577521396536474, 14042886066934894478, 469708796777240610, 69189869342388114, 7822646526794590, 500301348299373] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4668.2.1
    · exact block4681.2.1
    · exact block4682.2.1
    · exact block4683.2.1
    · exact block4684.2.1
    · exact block4685.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([630690741140043231308, 13937233822890177003, 473693298319527506, 70236055905226820, 7968058338581281, 510723266016833] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4668.2.2
    · exact block4681.2.2
    · exact block4682.2.2
    · exact block4683.2.2
    · exact block4684.2.2
    · exact block4685.2.2


theorem block4666 : Check 12 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    1025454228633978921622 1025858913329741171142 1026595985297852735892 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([796589197377988609542, 16844002353144042732, 1250395249213848567, 123490590495092408, 6576379647719776, 120004517842730] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4667.1
    · exact block4686.1
    · exact block4687.1
    · exact block4688.1
    · exact block4689.1
    · exact block4690.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([795787800974515301910, 16877517241769896392, 1268084372845449714, 125426984853318715, 6681583901561600, 121235103702861] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4667.2.1
    · exact block4686.2.1
    · exact block4687.2.1
    · exact block4688.2.1
    · exact block4689.2.1
    · exact block4690.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([795283483585743288314, 16913185771254769729, 1286051364033653324, 127394897600306468, 6788479053948391, 122478308600894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4667.2.2
    · exact block4686.2.2
    · exact block4687.2.2
    · exact block4688.2.2
    · exact block4689.2.2
    · exact block4690.2.2


theorem block4691 : Check 12 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    28766938596861457923 29046013588683349061 29330052666257294025 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([15038322700732763691, 1341976679992486891, 117660880051166578, 5252184019557403, 54465395935271] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4692.1
    · exact block4693.1
    · exact block4694.1
    · exact block4695.1
    · exact block4696.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([15123963949988997885, 1360591448577869104, 119414707948521101, 5327737584596713, 54841037487319] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4692.2.1
    · exact block4693.2.1
    · exact block4694.2.1
    · exact block4695.2.1
    · exact block4696.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([15211651016567221177, 1379485900029633378, 121195441418115258, 5404385846922082, 55219269795813] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4692.2.2
    · exact block4693.2.2
    · exact block4694.2.2
    · exact block4695.2.2
    · exact block4696.2.2


theorem block4665 : Check 13 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    1405540818110419183260 1409979391907186439664 1414817574058713971622 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1025454228633978921622, 28766938596861457923, 2097062837523505493, 104992420971544720, 1657772678448842, 83578590186804] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4666.1
    · exact block4691.1
    · exact block4697.1
    · exact block4698.1
    · exact block4699.1
    · exact block4700.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1025858913329741171142, 29046013588683349061, 2125445007326363169, 106326857385485983, 1671774575270004, 82870021774131] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4666.2.1
    · exact block4691.2.1
    · exact block4697.2.1
    · exact block4698.2.1
    · exact block4699.2.1
    · exact block4700.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1026595985297852735892, 29330052666257294025, 2154231833305474293, 107678587872153750, 1685904719507891, 82167460512265] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4666.2.2
    · exact block4691.2.2
    · exact block4697.2.2
    · exact block4698.2.2
    · exact block4699.2.2
    · exact block4700.2.2


theorem block4702 : Check 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    27113737562603663075 27399700898169935993 27690017720523030524 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([13825804174244331403, 1335896133139962057, 103334733626928338, 3766993472294044, 11682817496606] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4703.1
    · exact block4704.1
    · exact block4705.1
    · exact block4706.1
    · exact block4707.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([13936079345222713433, 1353417824579306396, 104752263278504848, 3813659892726958, 11720066337024] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4703.2.1
    · exact block4704.2.1
    · exact block4705.2.1
    · exact block4706.2.1
    · exact block4707.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([14048244093312772460, 1371185504291527687, 106189679567909755, 3860911384536548, 11757433939557] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4703.2.2
    · exact block4704.2.2
    · exact block4705.2.2
    · exact block4706.2.2
    · exact block4707.2.2


theorem block4701 : Check 13 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    44513021416797988899 45013570485030723433 45521249163758044284 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([27113737562603663075, 1926421314887190559, 81378538876682771, 995248089363932, 186278949798064] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4702.1
    · exact block4708.1
    · exact block4709.1
    · exact block4710.1
    · exact block4711.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([27399700898169935993, 1950484953280034986, 82295465042888954, 998624392259256, 183926189929779] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4702.2.1
    · exact block4708.2.1
    · exact block4709.2.1
    · exact block4710.2.1
    · exact block4711.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([27690017720523030524, 1974863692263772531, 83222947299803225, 1002047487231040, 181603146135177] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4702.2.2
    · exact block4708.2.2
    · exact block4709.2.2
    · exact block4710.2.2
    · exact block4711.2.2


theorem block4664 : Check 14 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    1937938006330643088234 1948300987650498679074 1959146133047875140030 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1405540818110419183260, 44513021416797988899, 2075319330336357722, 48780407170689697, 4005870263623053, 978082626396472] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4665.1
    · exact block4701.1
    · exact block4712.1
    · exact block4713.1
    · exact block4714.1
    · exact block4715.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1409979391907186439664, 45013570485030723433, 2098076264246811399, 48976804083836012, 3928697311251548, 950006610173260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4665.2.1
    · exact block4701.2.1
    · exact block4712.2.1
    · exact block4713.2.1
    · exact block4714.2.1
    · exact block4715.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1414817574058713971622, 45521249163758044284, 2121100912410141692, 49178145191665314, 3853145889851412, 922736520428744] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4665.2.2
    · exact block4701.2.2
    · exact block4712.2.2
    · exact block4713.2.2
    · exact block4714.2.2
    · exact block4715.2.2


theorem block4718 : Check 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    24605857117478585168 24862095960830280062 25121773716476488293 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([12665570840618700344, 1231397720185373611, 83849488397457456, 2397193316618496, 412981632820] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4719.1
    · exact block4720.1
    · exact block4721.1
    · exact block4722.1
    · exact block4723.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([12777698757506102366, 1246237269831085862, 84874935048451144, 2421687492453291, 412734634877] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4719.2.1
    · exact block4720.2.1
    · exact block4721.2.1
    · exact block4722.2.1
    · exact block4723.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([12891431154182930229, 1261266781449377929, 85913156673698137, 2446435960163275, 412487784659] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4719.2.2
    · exact block4720.2.2
    · exact block4721.2.2
    · exact block4722.2.2
    · exact block4723.2.2


theorem block4717 : Check 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    39128080470898283736 39544212026547480078 39965641085333571813 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([24605857117478585168, 1638215012751076163, 57666602870410298, 854826889837069, 321895127903494] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4718.1
    · exact block4724.1
    · exact block4725.1
    · exact block4726.1
    · exact block4727.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([24862095960830280062, 1656586820176658279, 58215442344107379, 849559591062524, 316561320709745] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4718.2.1
    · exact block4724.2.1
    · exact block4725.2.1
    · exact block4726.2.1
    · exact block4727.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([25121773716476488293, 1675174016747437518, 58769768393843986, 844366847150094, 311315894782794] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4718.2.2
    · exact block4724.2.2
    · exact block4725.2.2
    · exact block4726.2.2
    · exact block4727.2.2


theorem block4716 : Check 14 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    53503087915246964920 54035046264004205606 54573920936327482573 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([39128080470898283736, 1648720658516968170, 40269904235105368, 6224607611697354, 1223564437255729] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4717.1
    · exact block4728.1
    · exact block4729.1
    · exact block4730.1
    · exact block4731.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([39544212026547480078, 1664187456477433562, 40143159609989423, 6092161888392676, 1184348410559078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4717.2.1
    · exact block4728.2.1
    · exact block4729.2.1
    · exact block4730.2.1
    · exact block4731.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([39965641085333571813, 1679822902054254798, 40022649050467949, 5962838400782386, 1146389282725328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4717.2.2
    · exact block4728.2.2
    · exact block4729.2.2
    · exact block4730.2.2
    · exact block4731.2.2


theorem block4663 : Check 15 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    2549237458214477831058 2564812347405553909374 2580955769985150601456 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1937938006330643088234, 53503087915246964920, 1642402890268518415, 111194504618899251, 20104207839359043, 2142503873865422] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4664.1
    · exact block4716.1
    · exact block4732.1
    · exact block4733.1
    · exact block4734.1
    · exact block4735.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1948300987650498679074, 54035046264004205606, 1645904039572375638, 108735671543887732, 19502677036624789, 2052113927410845] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4664.2.1
    · exact block4716.2.1
    · exact block4732.2.1
    · exact block4733.2.1
    · exact block4734.2.1
    · exact block4735.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([1959146133047875140030, 54573920936327482573, 1649660237665443374, 106343220816721886, 18920790051124036, 1965537436100843] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4664.2.2
    · exact block4716.2.2
    · exact block4732.2.2
    · exact block4733.2.2
    · exact block4734.2.2
    · exact block4735.2.2


theorem block4739 : Check 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    21314828665176700317 21521845943426205428 21731321818221215186 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([11284890625736106221, 1058387493881536927, 63307057529672319, 1348271168218687, 20251893322815] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4740.1
    · exact block4741.1
    · exact block4742.1
    · exact block4743.1
    · exact block4744.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([11383897256028648252, 1069832604055841570, 63978098528020319, 1359087972632032, 20167197131996] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4740.2.1
    · exact block4741.2.1
    · exact block4742.2.1
    · exact block4743.2.1
    · exact block4744.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([11484140163354613914, 1081408451617530321, 64656372347203316, 1369993122220101, 20082855152243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4740.2.2
    · exact block4741.2.2
    · exact block4742.2.2
    · exact block4743.2.2
    · exact block4744.2.2


theorem block4738 : Check 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    32675673836584407645 32990835601827048940 33309576741478073186 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([21314828665176700317, 1299580101067938136, 38196473618115636, 1248168519388418, 471725213062350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4739.1
    · exact block4745.1
    · exact block4746.1
    · exact block4747.1
    · exact block4748.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([21521845943426205428, 1312343608833963369, 38475160802838872, 1232514282929727, 462279462953273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4739.2.1
    · exact block4745.2.1
    · exact block4746.2.1
    · exact block4747.2.1
    · exact block4748.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([21731321818221215186, 1325238283293197579, 38756406831155503, 1217078978595074, 453022853031433] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4739.2.2
    · exact block4745.2.2
    · exact block4746.2.2
    · exact block4747.2.2
    · exact block4748.2.2


theorem block4737 : Check 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    43879335043747131357 44249063855296679172 44623636723688184138 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([32675673836584407645, 1240666700068366229, 40645081209833317, 8747598065816759, 1432657467103624] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4738.1
    · exact block4749.1
    · exact block4750.1
    · exact block4751.1
    · exact block4752.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([32990835601827048940, 1249741061750410495, 40194923683755454, 8546655977109468, 1383037486794525] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4738.2.1
    · exact block4749.2.1
    · exact block4750.2.1
    · exact block4751.2.1
    · exact block4752.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([33309576741478073186, 1258917921185588140, 39755310385448949, 8350843313253852, 1335136090656737] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4738.2.2
    · exact block4749.2.2
    · exact block4750.2.2
    · exact block4751.2.2
    · exact block4752.2.2


theorem block4736 : Check 15 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    59532612889703591693 59750019903175314620 59978008413469416842 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([43879335043747131357, 1418759818521091854, 146021722236998752, 23838243211721981, 2240886332790754] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4737.1
    · exact block4753.1
    · exact block4754.1
    · exact block4755.1
    · exact block4756.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([44249063855296679172, 1413388274676383375, 142523507681177222, 23093053690617268, 2144246751222659] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4737.2.1
    · exact block4753.2.1
    · exact block4754.2.1
    · exact block4755.2.1
    · exact block4756.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([44623636723688184138, 1408332352089803303, 139122789079630531, 22373048068392608, 2051774810194380] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4737.2.2
    · exact block4753.2.2
    · exact block4754.2.2
    · exact block4755.2.2
    · exact block4756.2.2


theorem block4662 : Check 16 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    3291412162503943208548 3306032886016721904598 3321426028753208368868 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([2549237458214477831058, 59532612889703591693, 2851184904030579524, 371734082313077182, 37474074156076975, 2016459802310845] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4663.1
    · exact block4736.1
    · exact block4757.1
    · exact block4758.1
    · exact block4759.1
    · exact block4760.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([2564812347405553909374, 59750019903175314620, 2796954569820074686, 361086461102801350, 36166948829666119, 1933874750452002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4663.2.1
    · exact block4736.2.1
    · exact block4757.2.1
    · exact block4758.2.1
    · exact block4759.2.1
    · exact block4760.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([2580955769985150601456, 59978008413469416842, 2744393161659303352, 350781149756557251, 34907583527669256, 1854672007917011] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4663.2.2
    · exact block4736.2.2
    · exact block4757.2.2
    · exact block4758.2.2
    · exact block4759.2.2
    · exact block4760.2.2


theorem block4765 : Check 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    17704551056542519184 17859491665818818522 18016057877107808129 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([9717237373185606904, 860203762607636067, 45097472189611580, 698364211038780, 62287199494054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4766.1
    · exact block4767.1
    · exact block4768.1
    · exact block4769.1
    · exact block4770.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([9796700919789100314, 868407508116305922, 45502971831211314, 702189376009123, 61831069869210] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4766.2.1
    · exact block4767.2.1
    · exact block4768.2.1
    · exact block4769.2.1
    · exact block4770.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([9877041661971085881, 876693576828664061, 45912179193173128, 706038980734210, 61378280484998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4766.2.2
    · exact block4767.2.2
    · exact block4768.2.2
    · exact block4769.2.2
    · exact block4770.2.2


theorem block4764 : Check 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    26197789869579191808 26419769980506214762 26644015490954560257 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([17704551056542519184, 976874662480963417, 25154005896897323, 2023297273349490, 612491182265366] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4765.1
    · exact block4771.1
    · exact block4772.1
    · exact block4773.1
    · exact block4774.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([17859491665818818522, 985095988855327269, 25255962650096913, 1993460214450526, 598535836252209] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4765.2.1
    · exact block4771.2.1
    · exact block4772.2.1
    · exact block4773.2.1
    · exact block4774.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([18016057877107808129, 993390590450793244, 25359299652323572, 1964103852396536, 584898456746956] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4765.2.2
    · exact block4771.2.2
    · exact block4772.2.2
    · exact block4773.2.2
    · exact block4774.2.2


theorem block4763 : Check 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    35080311946223915040 35307308665851209874 35537817524223653025 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([26197789869579191808, 917113383421152623, 48480814161174413, 11151529222143986, 1576658393669299] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4764.1
    · exact block4775.1
    · exact block4776.1
    · exact block4777.1
    · exact block4778.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([26419769980506214762, 921278915280168082, 47700668359931169, 10880642951977857, 1519421750125686] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4764.2.1
    · exact block4775.2.1
    · exact block4776.2.1
    · exact block4777.2.1
    · exact block4778.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([26644015490954560257, 925515925045830025, 46937557284929961, 10617032844546947, 1464262939914450] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4764.2.2
    · exact block4775.2.2
    · exact block4776.2.2
    · exact block4777.2.2
    · exact block4778.2.2


theorem block4762 : Check 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    50960037735763979472 50945173717389537370 50941194439630192705 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([35080311946223915040, 1328708383851497078, 181956989244642266, 26485823519574705, 2221539014392679] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4763.1
    · exact block4779.1
    · exact block4780.1
    · exact block4781.1
    · exact block4782.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([35307308665851209874, 1315516838543928384, 177468302448722905, 25639776797149346, 2126139181798227] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4763.2.1
    · exact block4779.2.1
    · exact block4780.2.1
    · exact block4781.2.1
    · exact block4782.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([35537817524223653025, 1302741248594194048, 173106831964177026, 24822674426595646, 2034836116354875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4763.2.2
    · exact block4779.2.2
    · exact block4780.2.2
    · exact block4781.2.2
    · exact block4782.2.2


theorem block4761 : Check 16 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    87845412097515461352 86939330017291234562 86071315941130209953 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([50960037735763979472, 3193681856057781060, 420821384861844631, 37761644601215963, 1739603085378215] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4762.1
    · exact block4783.1
    · exact block4784.1
    · exact block4785.1
    · exact block4786.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([50945173717389537370, 3123619694732696326, 408813974072392443, 36465315231256289, 1673329806406669] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4762.2.1
    · exact block4783.2.1
    · exact block4784.2.1
    · exact block4785.2.1
    · exact block4786.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([50941194439630192705, 3055619154124647363, 397188691440144157, 35215199147567577, 1609581326076007] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4762.2.2
    · exact block4783.2.2
    · exact block4784.2.2
    · exact block4785.2.2
    · exact block4786.2.2


theorem block4661 : Check 17 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    4500498349154728177796 4497306096181213484890 4495533236723670023326 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([3291412162503943208548, 87845412097515461352, 6911817751265388720, 643463949990600538, 33377727045619805, 375670691161859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4662.1
    · exact block4761.1
    · exact block4787.1
    · exact block4788.1
    · exact block4789.1
    · exact block4790.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([3306032886016721904598, 86939330017291234562, 6731958819739498694, 624996316447709074, 32375568402944128, 368950435844711] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4662.2.1
    · exact block4761.2.1
    · exact block4787.2.1
    · exact block4788.2.1
    · exact block4789.2.1
    · exact block4790.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([3321426028753208368868, 86071315941130209953, 6557551009793933610, 607101135720500074, 31404026213199620, 362350397069844] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4662.2.2
    · exact block4761.2.2
    · exact block4787.2.2
    · exact block4788.2.2
    · exact block4789.2.2
    · exact block4790.2.2


theorem block4796 : Check 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    14319940749849785615 14430751394423676817 14542591709410768269 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([8161107920562608695, 674915057254735406, 31034326281158063, 402446371639332, 113141038065096] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4797.1
    · exact block4798.1
    · exact block4799.1
    · exact block4800.1
    · exact block4801.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([8221281298164495737, 680544061527079836, 31267969271992495, 402935274035613, 112025796598931] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4797.2.1
    · exact block4798.2.1
    · exact block4799.2.1
    · exact block4800.2.1
    · exact block4801.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([8282046537448826709, 686222345501525556, 31503408402055319, 403433172803309, 110921548168973] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4797.2.2
    · exact block4798.2.2
    · exact block4799.2.2
    · exact block4800.2.2
    · exact block4801.2.2


theorem block4795 : Check 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    20572197930265427319 20721290749162950985 20871793383452334389 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([14319940749849785615, 713343508990365547, 18330232715455724, 2937556141371299, 723857924868649] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4796.1
    · exact block4802.1
    · exact block4803.1
    · exact block4804.1
    · exact block4805.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([14430751394423676817, 718383909050272615, 18319110620267772, 2891071462532167, 705946290602336] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4796.2.1
    · exact block4802.2.1
    · exact block4803.2.1
    · exact block4804.2.1
    · exact block4805.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([14542591709410768269, 723463799375361692, 18309278510852299, 2845404649803007, 688477874032574] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4796.2.2
    · exact block4802.2.2
    · exact block4803.2.2
    · exact block4804.2.2
    · exact block4805.2.2


theorem block4794 : Check 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    28059899183992033799 28176926932103799361 28296791107837427613 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([20572197930265427319, 700296675751405844, 60065938019403068, 13046694072950634, 1640695307204113] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4795.1
    · exact block4806.1
    · exact block4807.1
    · exact block4808.1
    · exact block4809.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([20721290749162950985, 700996905377671141, 58974002036647984, 12718923337996952, 1579959014001573] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4795.2.1
    · exact block4806.2.1
    · exact block4807.2.1
    · exact block4808.2.1
    · exact block4809.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([20871793383452334389, 701762771704897171, 57906080149354716, 12400190301198868, 1521471095189931] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4795.2.2
    · exact block4806.2.2
    · exact block4807.2.2
    · exact block4808.2.2
    · exact block4809.2.2


theorem block4793 : Check 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    44794174506478089623 44600195520504515633 44417781659239449909 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([28059899183992033799, 1341342844567117415, 211813121857817317, 27704901340443245, 2091299904207316] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4794.1
    · exact block4810.1
    · exact block4811.1
    · exact block4812.1
    · exact block4813.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([28176926932103799361, 1321895358421742110, 206574274555727596, 26820543714588704, 2004108301404910] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4794.2.1
    · exact block4810.2.1
    · exact block4811.2.1
    · exact block4812.2.1
    · exact block4813.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([28296791107837427613, 1302967359151265554, 201483565331090165, 25966164976228078, 1920551937902213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4794.2.2
    · exact block4810.2.2
    · exact block4811.2.2
    · exact block4812.2.2
    · exact block4813.2.2


theorem block4792 : Check 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    84889237943682789215 83707812311127537289 82566985576913700797 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([44794174506478089623, 3522673706033035639, 447564332035923738, 35936666807189680, 1384780140510938] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4793.1
    · exact block4814.1
    · exact block4815.1
    · exact block4816.1
    · exact block4817.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([44600195520504515633, 3441537384483223432, 435077467662884599, 34751771537116808, 1337612603766623] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4793.2.1
    · exact block4814.2.1
    · exact block4815.2.1
    · exact block4816.2.1
    · exact block4817.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([44417781659239449909, 3362708588074956759, 422976412330584622, 33607140331193987, 1292051658897394] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4793.2.2
    · exact block4814.2.2
    · exact block4815.2.2
    · exact block4816.2.2
    · exact block4817.2.2


theorem block4791 : Check 17 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
    159891949518760346111 156766043500451622593 153737363107465659477 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([84889237943682789215, 7371165838247133721, 630835139297486293, 27858055604501152, 117734163548702] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4792.1
    · exact block4818.1
    · exact block4819.1
    · exact block4820.1
    · exact block4821.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([83707812311127537289, 7182877756059580702, 613598739799418741, 27092955580710427, 116550442416015] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4792.2.1
    · exact block4818.2.1
    · exact block4819.2.1
    · exact block4820.2.1
    · exact block4821.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 21 1 start)))
      (fun i => ([82566985576913700797, 7000067750375554700, 596867284430734715, 26349207601491345, 115378622635305] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4792.2.2
    · exact block4818.2.2
    · exact block4819.2.2
    · exact block4820.2.2
    · exact block4821.2.2


theorem block4660 : Check 18 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
    6614435327718157668410 6567167726408865796164 6522642477637426298216 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([4500498349154728177796, 159891949518760346111, 11612574285286020986, 618842096912584275, 12087097004114590, 1255514095290027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4661.1
    · exact block4791.1
    · exact block4822.1
    · exact block4823.1
    · exact block4824.1
    · exact block4825.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([4497306096181213484890, 156766043500451622593, 11321900020583923532, 604140297737380389, 11905578247731923, 1297635030317472] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4661.2.1
    · exact block4791.2.1
    · exact block4822.2.1
    · exact block4823.2.1
    · exact block4824.2.1
    · exact block4825.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 19 1 (many cos48 48 21 1 start))
      (fun i => ([4495533236723670023326, 153737363107465659477, 11039246292602979861, 589807222244833611, 11728286814309356, 1341169070282760] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4661.2.2
    · exact block4791.2.2
    · exact block4822.2.2
    · exact block4823.2.2
    · exact block4824.2.2
    · exact block4825.2.2


theorem block4832 : Check 12 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    11535690531873883389 11614171595433532333 11693305962060841596 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([6811676091269473205, 524759910120152288, 21348594898675975, 343915216045425, 160224697594680] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4833.1
    · exact block4834.1
    · exact block4835.1
    · exact block4836.1
    · exact block4837.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([6856323237775025525, 528597325651871226, 21482371292005237, 342477795133369, 158346999446469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4833.2.1
    · exact block4834.2.1
    · exact block4835.2.1
    · exact block4836.2.1
    · exact block4837.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([6901366519691256812, 532464167157796905, 21617021486699647, 341054016408131, 156491306334864] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4833.2.2
    · exact block4834.2.2
    · exact block4835.2.2
    · exact block4836.2.2
    · exact block4837.2.2


theorem block4831 : Check 13 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    16234953383497731125 16333311685585044781 16432586475853014100 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([11535690531873883389, 522957370508528355, 15940518662635928, 3759877321806883, 794710334658648] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4832.1
    · exact block4838.1
    · exact block4839.1
    · exact block4840.1
    · exact block4841.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([11614171595433532333, 525991444798283018, 15853813002589508, 3697847938105467, 774117855232823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4832.2.1
    · exact block4838.2.1
    · exact block4839.2.1
    · exact block4840.2.1
    · exact block4841.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([11693305962060841596, 529047667337729196, 15768808577323051, 3636963305223408, 754058966714791] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4832.2.2
    · exact block4838.2.2
    · exact block4839.2.2
    · exact block4840.2.2
    · exact block4841.2.2


theorem block4830 : Check 14 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    23029930025517196437 23070780980803058917 23114188038393112612 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([16234953383497731125, 575359997944175029, 71305582673459669, 14209723059512367, 1628221024914830] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4831.1
    · exact block4842.1
    · exact block4843.1
    · exact block4844.1
    · exact block4845.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([16333311685585044781, 573757365520558218, 69965529822885639, 13848340841707410, 1568171773103496] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4831.2.1
    · exact block4842.2.1
    · exact block4843.2.1
    · exact block4844.2.1
    · exact block4845.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([16432586475853014100, 572226399150348934, 68655077057047712, 13496972671665508, 1510337154679106] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4831.2.2
    · exact block4842.2.2
    · exact block4843.2.2
    · exact block4844.2.2
    · exact block4845.2.2


theorem block4829 : Check 15 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    40660514710555752485 40348065603728387301 40047602545986467516 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([23029930025517196437, 1397963011918250968, 230691526353486814, 27506263897131669, 1880219531290710] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4830.1
    · exact block4846.1
    · exact block4847.1
    · exact block4848.1
    · exact block4849.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([23070780980803058917, 1374248918064404847, 225071453656763409, 26646420852248984, 1805807710987519] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4830.2.1
    · exact block4846.2.1
    · exact block4847.2.1
    · exact block4848.2.1
    · exact block4849.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([23114188038393112612, 1351126735538930702, 219607243812829265, 25814916206506172, 1734340822863089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4830.2.2
    · exact block4846.2.2
    · exact block4847.2.2
    · exact block4848.2.2
    · exact block4849.2.2


theorem block4828 : Check 16 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    82462344847887854533 81138907310643110589 79855868096730045668 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([40660514710555752485, 3743671069129303129, 449861137503221869, 32488048610847065, 1011045542077880] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4829.1
    · exact block4850.1
    · exact block4851.1
    · exact block4852.1
    · exact block4853.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([40348065603728387301, 3657594414795499490, 437790470510324703, 31481574009006902, 981545500919602] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4829.2.1
    · exact block4850.2.1
    · exact block4851.2.1
    · exact block4852.2.1
    · exact block4853.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([40047602545986467516, 3573871662860231141, 426075859659540064, 30507034898626892, 952906204794184] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4829.2.2
    · exact block4850.2.2
    · exact block4851.2.2
    · exact block4852.2.2
    · exact block4853.2.2


theorem block4827 : Check 17 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    157034612791448191517 153869821397021009653 150796010916950069900 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([82462344847887854533, 7478343189424484121, 585502813768578216, 21669354898243331, 2221310925015] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4828.1
    · exact block4854.1
    · exact block4855.1
    · exact block4856.1
    · exact block4857.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([81138907310643110589, 7295164022832264048, 570548602946580417, 21137498166155931, 2218230304180] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4828.2.1
    · exact block4854.2.1
    · exact block4855.2.1
    · exact block4856.2.1
    · exact block4857.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([79855868096730045668, 7117033734127863949, 556001358177036900, 20618903390154246, 2215153955698] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4828.2.2
    · exact block4854.2.2
    · exact block4855.2.2
    · exact block4856.2.2
    · exact block4857.2.2


theorem block4826 : Check 18 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
    259148858650330649221 253621339157356677725 248245188576389932772 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([157034612791448191517, 11142077248604609991, 525760837249381306, 9994363805036473, 2471758393703706] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4827.1
    · exact block4858.1
    · exact block4859.1
    · exact block4860.1
    · exact block4861.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([153869821397021009653, 10880292859810825390, 514492062795374859, 9998224499968718, 2588886922566835] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4827.2.1
    · exact block4858.2.1
    · exact block4859.2.1
    · exact block4860.2.1
    · exact block4861.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 2 (many cos48 48 21 1 start))
      (fun i => ([150796010916950069900, 10625254254011251639, 503481220690878964, 10006539942266928, 2711565788513308] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4827.2.2
    · exact block4858.2.2
    · exact block4859.2.2
    · exact block4860.2.2
    · exact block4861.2.2


theorem block4031 : Check 19 6 (many cos48 48 21 1 start)
    775503598677644698057949 814666597600834068328257 861874639739335413135930 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 6 (many cos48 48 21 1 start)
      (fun i => ([678348439310046509074329, 6614435327718157668410, 259148858650330649221, 13216325774242934868, 448897360907920118, 50602946541615927, 14697808245271004] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4032.1
    · exact block4660.1
    · exact block4826.1
    · exact block4862.1
    · exact block4863.1
    · exact block4864.1
    · exact block4865.1
  · refine merge cos48 48 (charge 2240 4 2) 18 6 (many cos48 48 21 1 start)
      (fun i => ([718452533910941918895045, 6567167726408865796164, 253621339157356677725, 12946009715322956207, 449580020552240258, 54462661356941000, 16453643431498261] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4032.2.1
    · exact block4660.2.1
    · exact block4826.2.1
    · exact block4862.2.1
    · exact block4863.2.1
    · exact block4864.2.1
    · exact block4865.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 6 (many cos48 48 21 1 start)
      (fun i => ([766558405403973913986394, 6522642477637426298216, 248245188576389932772, 12682476443644617686, 450743441573377731, 58644797585627491, 18419234871838143] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4032.2.2
    · exact block4660.2.2
    · exact block4826.2.2
    · exact block4862.2.2
    · exact block4863.2.2
    · exact block4864.2.2
    · exact block4865.2.2


theorem block4876 : Check 9 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    421663507981966228734 423262553594517735248 425079334054283197199 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([281609324065459972534, 11470469103916726204, 604781203102093146, 14129051764291744, 295653622760150, 133385071597400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4877.1
    · exact block4878.1
    · exact block4879.1
    · exact block4880.1
    · exact block4881.1
    · exact block4882.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([284831444783646514472, 11335163550580211408, 598238344031793929, 14022684905460182, 297628388892144, 134827507786358] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4877.2.1
    · exact block4878.2.1
    · exact block4879.2.1
    · exact block4880.2.1
    · exact block4881.2.1
    · exact block4882.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([288251096554147186583, 11201582844170068020, 591767573233873082, 13917194449590528, 299617946879092, 136285542588673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4877.2.2
    · exact block4878.2.2
    · exact block4879.2.2
    · exact block4880.2.2
    · exact block4881.2.2
    · exact block4882.2.2


theorem block4875 : Check 10 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    571560355824664914356 571689486977378022044 572052853163540674353 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([421663507981966228734, 13464338498349205887, 345605795419121602, 14357676000153438, 3334182685908477, 433823361150296] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4876.1
    · exact block4883.1
    · exact block4884.1
    · exact block4885.1
    · exact block4886.1
    · exact block4887.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([423262553594517735248, 13324597256351687654, 343410739707736636, 14498608638916632, 3381103478806477, 442320675503003] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4876.2.1
    · exact block4883.2.1
    · exact block4884.2.1
    · exact block4885.2.1
    · exact block4886.2.1
    · exact block4887.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([425079334054283197199, 13186393760809121617, 341238726834442689, 14641283546037744, 3428728030491649, 450984427068812] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4876.2.2
    · exact block4883.2.2
    · exact block4884.2.2
    · exact block4885.2.2
    · exact block4886.2.2
    · exact block4887.2.2


theorem block4874 : Check 11 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    720560363688766666376 720050220029946790662 719789079786991559593 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([571560355824664914356, 12590144736345828410, 435658781664612894, 63819100634795623, 6915797227047919, 419293909733400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4875.1
    · exact block4888.1
    · exact block4889.1
    · exact block4890.1
    · exact block4891.1
    · exact block4892.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([571689486977378022044, 12502938869213356397, 439389979435153551, 64738610579028713, 7037257563704368, 427366612825504] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4875.2.1
    · exact block4888.2.1
    · exact block4889.2.1
    · exact block4890.2.1
    · exact block4891.2.1
    · exact block4892.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([572052853163540674353, 12416834346222788884, 443181902273104780, 65672460586223924, 7160889896354649, 435594740391230] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4875.2.2
    · exact block4888.2.2
    · exact block4889.2.2
    · exact block4890.2.2
    · exact block4891.2.2
    · exact block4892.2.2


theorem block4873 : Check 12 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    928638053958675777878 929239421516519631552 930118899023274756213 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([720560363688766666376, 15290516418148685671, 1149839413284039819, 109266039525506610, 5439577666777865, 78130677434501] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4874.1
    · exact block4893.1
    · exact block4894.1
    · exact block4895.1
    · exact block4896.1
    · exact block4897.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([720050220029946790662, 15326658592407332437, 1165234222606703953, 110865212312976369, 5518860310827141, 78776510221175] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4874.2.1
    · exact block4893.2.1
    · exact block4894.2.1
    · exact block4895.2.1
    · exact block4896.2.1
    · exact block4897.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([719789079786991559593, 15364598592497483798, 1180856443740077346, 112488618355173446, 5599305093542466, 79427681499745] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4874.2.2
    · exact block4893.2.2
    · exact block4894.2.2
    · exact block4895.2.2
    · exact block4896.2.2
    · exact block4897.2.2


theorem block4898 : Check 12 4 (many cos48 48 13 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    26026854925761233311 26268070707741706450 26513269939834356232 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([13700241153972218479, 1217425474035284686, 102182653490685998, 4199542058029138, 27559367083811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4899.1
    · exact block4900.1
    · exact block4901.1
    · exact block4902.1
    · exact block4903.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([13778931512519044634, 1233290730863585826, 103593569445389321, 4253892831177028, 27694439185413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4899.2.1
    · exact block4900.2.1
    · exact block4901.2.1
    · exact block4902.2.1
    · exact block4903.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([13859317714218193176, 1249379066056502877, 105024495807168937, 4308953594356052, 27830173293243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4899.2.2
    · exact block4900.2.2
    · exact block4901.2.2
    · exact block4902.2.2
    · exact block4903.2.2


theorem block4872 : Check 13 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    1269436479378522321204 1273453296165313213812 1277801189355295729237 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([928638053958675777878, 26026854925761233311, 1839023530425306061, 85886818677828980, 1175639944070048, 123070483438923] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4873.1
    · exact block4898.1
    · exact block4904.1
    · exact block4905.1
    · exact block4906.1
    · exact block4907.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([929239421516519631552, 26268070707741706450, 1862109827446760426, 86878036649867215, 1182922060470022, 121805521222555] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4873.2.1
    · exact block4898.2.1
    · exact block4904.2.1
    · exact block4905.2.1
    · exact block4906.2.1
    · exact block4907.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([930118899023274756213, 26513269939834356232, 1885500937363321070, 87880929144239756, 1190267420772178, 120553560737912] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4873.2.2
    · exact block4898.2.2
    · exact block4904.2.2
    · exact block4905.2.2
    · exact block4906.2.2
    · exact block4907.2.2


theorem block4909 : Check 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    24292148658905655342 24533132199359823918 24777525754579576899 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([12563320199721439070, 1191465366151634699, 87711897281569535, 2874753831188307, 1742038465251] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4910.1
    · exact block4911.1
    · exact block4912.1
    · exact block4913.1
    · exact block4914.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([12660199506237934302, 1206039542932934557, 88816121706558717, 2906297556342762, 1744181127223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4910.2.1
    · exact block4911.2.1
    · exact block4912.2.1
    · exact block4913.2.1
    · exact block4914.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([12758614876962361019, 1220803964546333694, 89934544326832685, 2938192380617752, 1746326424614] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4910.2.2
    · exact block4911.2.2
    · exact block4912.2.2
    · exact block4913.2.2
    · exact block4914.2.2


theorem block4908 : Check 13 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    39124234666384969774 39533170611651017422 39947516763476204627 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([24292148658905655342, 1656644898377237123, 64554465360589237, 806033214601523, 239161808751689] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4909.1
    · exact block4915.1
    · exact block4916.1
    · exact block4917.1
    · exact block4918.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([24533132199359823918, 1675697860857301299, 65205089369995785, 805047148079091, 235741988397085] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4909.2.1
    · exact block4915.2.1
    · exact block4916.2.1
    · exact block4917.2.1
    · exact block4918.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([24777525754579576899, 1694980316344021653, 65862468290157385, 804103190042911, 232371068706507] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4909.2.2
    · exact block4915.2.2
    · exact block4916.2.2
    · exact block4917.2.2
    · exact block4918.2.2


theorem block4871 : Check 14 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    1733267619360813016368 1742047577185702807056 1751220705728841080755 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([1269436479378522321204, 39124234666384969774, 1723155034216124870, 40575835349419534, 4790269409938232, 1040736532730667] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4872.1
    · exact block4908.1
    · exact block4919.1
    · exact block4920.1
    · exact block4921.1
    · exact block4922.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([1273453296165313213812, 39533170611651017422, 1740166848402313864, 40599196965297977, 4695591465078300, 1009934167398822] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4872.2.1
    · exact block4908.2.1
    · exact block4919.2.1
    · exact block4920.2.1
    · exact block4921.2.1
    · exact block4922.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([1277801189355295729237, 39947516763476204627, 1757364396136592768, 40627170100894055, 4602973685446697, 980043450385449] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4872.2.2
    · exact block4908.2.2
    · exact block4919.2.2
    · exact block4920.2.2
    · exact block4921.2.2
    · exact block4922.2.2


theorem block4925 : Check 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    21731946952979957655 21942277134085441927 22155222508965422594 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([11404326430642626711, 1076427931628452987, 69213065524107837, 1717821862383802, 7074820927331] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4926.1
    · exact block4927.1
    · exact block4928.1
    · exact block4929.1
    · exact block4930.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([11499748375450958175, 1088426057007224081, 69981253065346190, 1733040997169544, 7057318684821] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4926.2.1
    · exact block4927.2.1
    · exact block4928.2.1
    · exact block4929.2.1
    · exact block4930.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([11596439205430636450, 1100565881826271257, 70758120953131485, 1748397134175279, 7039859740720] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4926.2.2
    · exact block4927.2.2
    · exact block4928.2.2
    · exact block4929.2.2
    · exact block4930.2.2


theorem block4924 : Check 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    33841445101726232959 34172721867850018711 34507904749961953706 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([21731946952979957655, 1376224240021784345, 44288268365994288, 958047553090912, 383016630576778] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4925.1
    · exact block4931.1
    · exact block4932.1
    · exact block4933.1
    · exact block4934.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([21942277134085441927, 1390304629945089872, 44651746535716496, 948381088295973, 376098907574423] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4925.2.1
    · exact block4931.2.1
    · exact block4932.2.1
    · exact block4933.2.1
    · exact block4934.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([22155222508965422594, 1404535674625047278, 45018546123336747, 938838719055050, 369306126644335] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4925.2.2
    · exact block4931.2.2
    · exact block4932.2.2
    · exact block4933.2.2
    · exact block4934.2.2


theorem block4923 : Check 14 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    45734317663991401871 46140724353075873327 46552281739864628762 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([33841445101726232959, 1343122518912238132, 37409399338159756, 7178830496628364, 1271515684957629] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4924.1
    · exact block4935.1
    · exact block4936.1
    · exact block4937.1
    · exact block4938.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([34172721867850018711, 1354050993110218029, 37132098426881240, 7023263046737870, 1229985037709299] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4924.2.1
    · exact block4935.2.1
    · exact block4936.2.1
    · exact block4937.2.1
    · exact block4938.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([34507904749961953706, 1365095102201123232, 36862211207026650, 6871441540112855, 1189810877589890] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4924.2.2
    · exact block4935.2.2
    · exact block4936.2.2
    · exact block4937.2.2
    · exact block4938.2.2


theorem block4870 : Check 15 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    2258993023712905925966 2271511694208012501174 2284492776641471493727 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([1733267619360813016368, 45734317663991401871, 1421822684556004873, 122138037838891546, 20903811758113662, 2061636318071229] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4871.1
    · exact block4923.1
    · exact block4939.1
    · exact block4940.1
    · exact block4941.1
    · exact block4942.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([1742047577185702807056, 46140724353075873327, 1420536712857126072, 119371109828042452, 20280940261083951, 1976280316743929] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4871.2.1
    · exact block4923.2.1
    · exact block4939.2.1
    · exact block4940.2.1
    · exact block4941.2.1
    · exact block4942.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([1751220705728841080755, 46552281739864628762, 1419503036748332595, 116678149521867379, 19678217736707250, 1894458230151601] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4871.2.2
    · exact block4923.2.2
    · exact block4939.2.2
    · exact block4940.2.2
    · exact block4941.2.2
    · exact block4942.2.2


theorem block4946 : Check 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    18496208149077554244 18661338406126687719 18828276360316013351 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([10020113942525801708, 904215598466668126, 50538564586896987, 899700151471524, 40841492861942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4947.1
    · exact block4948.1
    · exact block4949.1
    · exact block4950.1
    · exact block4951.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([10101865944507967447, 913175060033690414, 51018452015308466, 905610834194745, 40599142972621] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4947.2.1
    · exact block4948.2.1
    · exact block4949.2.1
    · exact block4950.2.1
    · exact block4951.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([10184564418614226223, 922228106589201608, 51502973635481779, 911562188685811, 40358231166601] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4947.2.2
    · exact block4948.2.2
    · exact block4949.2.2
    · exact block4950.2.2
    · exact block4951.2.2


theorem block4945 : Check 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    27750725522827543812 27994048863733075751 28239933207476155783 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([18496208149077554244, 1062910988961548627, 28814204936071765, 1598108487450552, 534316999591283] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4946.1
    · exact block4952.1
    · exact block4953.1
    · exact block4954.1
    · exact block4955.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([18661338406126687719, 1072320098314915638, 28972863622016354, 1576060704311782, 522937601293338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4946.2.1
    · exact block4952.2.1
    · exact block4953.2.1
    · exact block4954.2.1
    · exact block4955.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([18828276360316013351, 1081816799102678940, 29133110819599054, 1554343307841496, 511800551087859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4946.2.2
    · exact block4952.2.2
    · exact block4953.2.2
    · exact block4954.2.2
    · exact block4955.2.2


theorem block4944 : Check 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    37101842859280612164 37368283255110016983 37638410854942515255 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([27750725522827543812, 998979806739555412, 42668022328229862, 9747765102980151, 1457366460233971] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4945.1
    · exact block4956.1
    · exact block4957.1
    · exact block4958.1
    · exact block4959.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([27994048863733075751, 1004685102148726032, 42066170826046624, 9520688588939577, 1406464969746721] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4945.2.1
    · exact block4956.2.1
    · exact block4957.2.1
    · exact block4958.2.1
    · exact block4959.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([28239933207476155783, 1010465132350611336, 41477328401885738, 9299476435537352, 1357341317438488] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4945.2.2
    · exact block4956.2.2
    · exact block4957.2.2
    · exact block4958.2.2
    · exact block4959.2.2


theorem block4943 : Check 15 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    52091231795035617684 52165664730752360935 52249882912026233623 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([37101842859280612164, 1294158720541396189, 159420274988849053, 24257100494963964, 2112834740788243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4944.1
    · exact block4960.1
    · exact block4961.1
    · exact block4962.1
    · exact block4963.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([37368283255110016983, 1284770443835561340, 155608916014218606, 23506721848484107, 2024302591569704] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4944.2.1
    · exact block4960.2.1
    · exact block4961.2.1
    · exact block4962.2.1
    · exact block4963.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([37638410854942515255, 1275722196889706972, 151902560442097812, 22781292168533369, 1939480122665456] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4944.2.2
    · exact block4960.2.2
    · exact block4961.2.2
    · exact block4962.2.2
    · exact block4963.2.2


theorem block4869 : Check 16 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    2929169183964181897734 2939120722254763555004 2949731254770148289477 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([2258993023712905925966, 52091231795035617684, 2898343083866383528, 380495232832478288, 35452937167819361, 1695792070020059] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4870.1
    · exact block4943.1
    · exact block4964.1
    · exact block4965.1
    · exact block4966.1
    · exact block4967.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([2271511694208012501174, 52165664730752360935, 2839164170875944578, 369904268498494391, 34265608961446352, 1631990856075060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4870.2.1
    · exact block4943.2.1
    · exact block4964.2.1
    · exact block4965.2.1
    · exact block4966.2.1
    · exact block4967.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([2284492776641471493727, 52249882912026233623, 2781709972799750148, 359642702872216470, 33119687312553710, 1570590051338725] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4870.2.2
    · exact block4943.2.2
    · exact block4964.2.2
    · exact block4965.2.2
    · exact block4966.2.2
    · exact block4967.2.2


theorem block4972 : Check 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    15068224292482649629 15188071288804372056 15309071268028722251 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([8487144163052440933, 716627182369439748, 34656144024233203, 463599154420943, 92502559476479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4973.1
    · exact block4974.1
    · exact block4975.1
    · exact block4976.1
    · exact block4977.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([8550772229323411080, 722826089341334553, 34930996790057835, 464986825474350, 91677710857332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4973.2.1
    · exact block4974.2.1
    · exact block4975.2.1
    · exact block4976.2.1
    · exact block4977.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([8615048829566421363, 729081332188064662, 35208070471390199, 466385192666730, 90860217442716] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4973.2.2
    · exact block4974.2.2
    · exact block4975.2.2
    · exact block4976.2.2
    · exact block4977.2.2


theorem block4971 : Check 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    21844835150262318349 22010004942610742160 22176756624474837275 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([15068224292482649629, 776673489737702937, 19633154425833145, 2541082228047248, 669537647533613] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4972.1
    · exact block4978.1
    · exact block4979.1
    · exact block4980.1
    · exact block4981.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([15188071288804372056, 782457143719327782, 19656171965983953, 2502213638906046, 653596276446219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4972.2.1
    · exact block4978.2.1
    · exact block4979.2.1
    · exact block4980.2.1
    · exact block4981.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([15309071268028722251, 788287496701773359, 19680364393521735, 2464002687467345, 638034461778217] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4972.2.2
    · exact block4978.2.2
    · exact block4979.2.2
    · exact block4980.2.2
    · exact block4981.2.2


theorem block4970 : Check 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    29508297585897026773 29654190046843598016 29802938358587430379 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([21844835150262318349, 744086994750182225, 54150293631455044, 12062876701135832, 1571711002623934] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4971.1
    · exact block4982.1
    · exact block4983.1
    · exact block4984.1
    · exact block4985.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([22010004942610742160, 745802232879692465, 53207367269099849, 11767329886255441, 1514741898546603] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4971.2.1
    · exact block4982.2.1
    · exact block4983.2.1
    · exact block4984.2.1
    · exact block4985.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([22176756624474837275, 747579636952659455, 52284799906548197, 11479751158920432, 1459837728044182] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4971.2.2
    · exact block4982.2.2
    · exact block4983.2.2
    · exact block4984.2.2
    · exact block4985.2.2


theorem block4969 : Check 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    45376995421739619333 45248120700000179304 45129857067071799939 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([29508297585897026773, 1287948436616875917, 195333505753768625, 26386346518500137, 2046444764070865] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4970.1
    · exact block4986.1
    · exact block4987.1
    · exact block4988.1
    · exact block4989.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([29654190046843598016, 1271343919765761775, 190579748655260632, 25558529538186712, 1962023880141071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4970.2.1
    · exact block4986.2.1
    · exact block4987.2.1
    · exact block4988.2.1
    · exact block4989.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([29802938358587430379, 1255194045405909353, 185958391115809940, 24758362169062245, 1881085565479021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4970.2.2
    · exact block4986.2.2
    · exact block4987.2.2
    · exact block4988.2.2
    · exact block4989.2.2


theorem block4968 : Check 16 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    82980428267391238885 81946493393579759112 80949570204761861539 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([45376995421739619333, 3291134874395291648, 422339097323645172, 34873682100509841, 1391105469092958] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4969.1
    · exact block4990.1
    · exact block4991.1
    · exact block4992.1
    · exact block4993.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([45248120700000179304, 3217554775068666399, 410703206090933687, 33736240206163287, 1343616265663434] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4969.2.1
    · exact block4990.2.1
    · exact block4991.2.1
    · exact block4992.2.1
    · exact block4993.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([45129857067071799939, 3146051346182447910, 399422961519792414, 32637103749088563, 1297748236539148] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4969.2.2
    · exact block4990.2.2
    · exact block4991.2.2
    · exact block4992.2.2
    · exact block4993.2.2


theorem block4868 : Check 17 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    4086772169951832564248 4078035730704796018548 4070569388732188418515 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([2929169183964181897734, 82980428267391238885, 6930890923405915744, 604460248825651212, 27523018877085460, 137655040084817] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4869.1
    · exact block4968.1
    · exact block4994.1
    · exact block4995.1
    · exact block4996.1
    · exact block4997.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([2939120722254763555004, 81946493393579759112, 6756377100699299535, 588111397308445745, 26771520118822366, 136159127545067] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4869.2.1
    · exact block4968.2.1
    · exact block4994.2.1
    · exact block4995.2.1
    · exact block4996.2.1
    · exact block4997.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([2949731254770148289477, 80949570204761861539, 6586896288316885776, 572237500841155729, 26040882142169394, 134679471252274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4869.2.2
    · exact block4968.2.2
    · exact block4994.2.2
    · exact block4995.2.2
    · exact block4996.2.2
    · exact block4997.2.2


theorem block5003 : Check 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    11957937922548623679 12040993307321454453 12124753917339235007 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([7011390693744238711, 547860683299752698, 22935226038815647, 338946154725865, 148128782722511] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5004.1
    · exact block5005.1
    · exact block5006.1
    · exact block5007.1
    · exact block5008.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([7058114243562110357, 551962476468710047, 23084270635527111, 337919012128220, 146459273056876] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5004.2.1
    · exact block5005.2.1
    · exact block5006.2.1
    · exact block5007.2.1
    · exact block5008.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([7105260631748826071, 556096478763099874, 23234317363673493, 336903171233740, 144808579872902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5004.2.2
    · exact block5005.2.2
    · exact block5006.2.2
    · exact block5007.2.2
    · exact block5008.2.2


theorem block5002 : Check 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    16888683749494909647 16994646607969246821 17101588638813398703 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([11957937922548623679, 552699307968896020, 15992178949615036, 3532068350161306, 769555074949697] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5003.1
    · exact block5009.1
    · exact block5010.1
    · exact block5011.1
    · exact block5012.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([12040993307321454453, 556041684730558188, 15922142038043038, 3474673712899456, 749928442344460] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5003.2.1
    · exact block5009.2.1
    · exact block5010.2.1
    · exact block5011.2.1
    · exact block5012.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([12124753917339235007, 559408510052634305, 15853646213423551, 3418321690428311, 730802364826130] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5003.2.2
    · exact block5009.2.2
    · exact block5010.2.2
    · exact block5011.2.2
    · exact block5012.2.2


theorem block5001 : Check 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    23691015046195961295 23745772830007217549 23803051390499448335 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([16888683749494909647, 588824076786074891, 67748241187480945, 13754067969084779, 1603169931387307] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5002.1
    · exact block5013.1
    · exact block5014.1
    · exact block5015.1
    · exact block5016.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([16994646607969246821, 587699674206657772, 66490217673877143, 13407866300134347, 1544492662959876] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5002.2.1
    · exact block5013.2.1
    · exact block5014.2.1
    · exact block5015.2.1
    · exact block5016.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([17101588638813398703, 586642977871827131, 65259748499021983, 13071173633831273, 1487963028269016] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5002.2.2
    · exact block5013.2.2
    · exact block5014.2.2
    · exact block5015.2.2
    · exact block5016.2.2


theorem block5000 : Check 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    40810569482943312983 40529471901555776549 40259860660588864767 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([23691015046195961295, 1359712582086780467, 222806484639121318, 27015627647272591, 1874879000092088] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5001.1
    · exact block5017.1
    · exact block5018.1
    · exact block5019.1
    · exact block5020.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([23745772830007217549, 1337428499778363873, 217409438726830796, 26176001063337730, 1800781865681347] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5001.2.1
    · exact block5017.2.1
    · exact block5018.2.1
    · exact block5019.2.1
    · exact block5020.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([23803051390499448335, 1315702301468716117, 212161314554080185, 25363921844676233, 1729613125757725] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5001.2.2
    · exact block5017.2.2
    · exact block5018.2.2
    · exact block5019.2.2
    · exact block5020.2.2


theorem block4999 : Check 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    81424902188825416367 80167730857703608717 78949423910092605359 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([40810569482943312983, 3626265842688672324, 439794535647503651, 32270170377874548, 1030728546290727] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5000.1
    · exact block5021.1
    · exact block5022.1
    · exact block5023.1
    · exact block5024.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([40529471901555776549, 3543587663417826306, 428035413282573663, 31271932953562469, 1000367219340925] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5000.2.1
    · exact block5021.2.1
    · exact block5022.2.1
    · exact block5023.2.1
    · exact block5024.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([40259860660588864767, 3463165215784204528, 416622328700850040, 30305350964731816, 970900221142831] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5000.2.2
    · exact block5021.2.2
    · exact block5022.2.2
    · exact block5023.2.2
    · exact block5024.2.2


theorem block4998 : Check 17 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    154289834028712025255 151238583942363940453 148275413249551723551 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([81424902188825416367, 7287862779725904787, 577645510686484736, 21826656552292213, 5270995649132] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4999.1
    · exact block5025.1
    · exact block5026.1
    · exact block5027.1
    · exact block5028.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([80167730857703608717, 7109943941965861886, 562914386110606263, 21289753951940182, 5259738550032] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4999.2.1
    · exact block5025.2.1
    · exact block5026.2.1
    · exact block5027.2.1
    · exact block5028.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([78949423910092605359, 6936921257645334393, 548583941857871259, 20766271800614220, 5248505492362] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4999.2.2
    · exact block5025.2.2
    · exact block5026.2.2
    · exact block5027.2.2
    · exact block5028.2.2


theorem block4867 : Check 18 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    6109240824549767298670 6058850732021574131942 6010896304787065009201 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([4086772169951832564248, 154289834028712025255, 10922758565788854434, 522428806277686762, 9888603313658128, 2330590998522291] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4868.1
    · exact block4998.1
    · exact block5029.1
    · exact block5030.1
    · exact block5031.1
    · exact block5032.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([4078035730704796018548, 151238583942363940453, 10666583820110450104, 511220619393113103, 9876890974454397, 2437758103603272] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4868.2.1
    · exact block4998.2.1
    · exact block5029.2.1
    · exact block5030.2.1
    · exact block5031.2.1
    · exact block5032.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([4070569388732188418515, 148275413249551723551, 10417003581857145391, 500268791998466515, 9869270343957478, 2549853052488128] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4868.2.2
    · exact block4998.2.2
    · exact block5029.2.2
    · exact block5030.2.2
    · exact block5031.2.2
    · exact block5032.2.2


theorem block5039 : Check 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    9479279824032980668 9536373591467659681 9593901949183344225 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([5770458357586142212, 415800956608842966, 15272369179518257, 398314744689340, 195680089849855] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5040.1
    · exact block5041.1
    · exact block5042.1
    · exact block5043.1
    · exact block5044.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([5804148534006918265, 418504372007187274, 15351909577484521, 395434164492802, 193147392490316] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5040.2.1
    · exact block5041.2.1
    · exact block5042.2.1
    · exact block5043.2.1
    · exact block5044.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([5838113421312798729, 421226224370601325, 15431910551723398, 392578751530881, 190647475961572] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5040.2.2
    · exact block5041.2.2
    · exact block5042.2.2
    · exact block5043.2.2
    · exact block5044.2.2


theorem block5038 : Check 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    13196786030332950116 13262719561002206777 13329306012549294921 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([9479279824032980668, 398123357305560621, 15838042717904366, 4349920205504139, 825554753102953] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5039.1
    · exact block5045.1
    · exact block5046.1
    · exact block5047.1
    · exact block5048.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([9536373591467659681, 399977813765584770, 15700475061032893, 4276623133732166, 803757354103137] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5039.2.1
    · exact block5045.2.1
    · exact block5046.2.1
    · exact block5047.2.1
    · exact block5048.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([9593901949183344225, 401846295265113227, 15565104517083238, 4204707036525738, 782535479138972] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5039.2.2
    · exact block5045.2.2
    · exact block5046.2.2
    · exact block5047.2.2
    · exact block5048.2.2


theorem block5037 : Check 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    19683295168335449788 19676529002546001825 19672190347380867481 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([13196786030332950116, 510846786232214747, 79427402491363106, 14641573157650840, 1559177956702517] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5038.1
    · exact block5049.1
    · exact block5050.1
    · exact block5051.1
    · exact block5052.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([13262719561002206777, 507827320430937542, 77936013695564183, 14271262287607754, 1502884762456637] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5038.2.1
    · exact block5049.2.1
    · exact block5050.2.1
    · exact block5051.2.1
    · exact block5052.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([13329306012549294921, 504887051985963124, 76477287602353122, 13911094764950707, 1448624000560626] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5038.2.2
    · exact block5049.2.2
    · exact block5050.2.2
    · exact block5051.2.2
    · exact block5052.2.2


theorem block5036 : Check 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    37826850570186638836 37451548846419527777 37088083841109336401 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([19683295168335449788, 1446847755693578094, 237628533727021013, 26236369329257635, 1632795519863479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5037.1
    · exact block5053.1
    · exact block5054.1
    · exact block5055.1
    · exact block5056.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([19676529002546001825, 1420959518289175142, 231996877717310778, 25445584952202355, 1572494617136924] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5037.2.1
    · exact block5053.2.1
    · exact block5054.2.1
    · exact block5055.2.1
    · exact block5056.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([19672190347380867481, 1395689301961547811, 226516474327901328, 24679780096751175, 1514420691901060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5037.2.2
    · exact block5053.2.2
    · exact block5054.2.2
    · exact block5055.2.2
    · exact block5056.2.2


theorem block5035 : Check 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    79636860136121610892 78288553148236788897 76978021813573908761 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([37826850570186638836, 3815146152977722048, 432271511929437651, 28234320859726644, 676611768464965] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5036.1
    · exact block5057.1
    · exact block5058.1
    · exact block5059.1
    · exact block5060.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([37451548846419527777, 3729841062212020225, 421253666317231089, 27425660085237403, 660418111247268] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5036.2.1
    · exact block5057.2.1
    · exact block5058.2.1
    · exact block5059.2.1
    · exact block5060.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([37088083841109336401, 3646763217119424684, 410542452678394401, 26640611838769117, 644612024193595] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5036.2.2
    · exact block5057.2.2
    · exact block5058.2.2
    · exact block5059.2.2
    · exact block5060.2.2


theorem block5034 : Check 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    150747508151507029076 147747604908626621601 144827909399952667481 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([79636860136121610892, 7262470290840658032, 520788998921193843, 15966857473103065, 63142213262726] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5035.1
    · exact block5061.1
    · exact block5062.1
    · exact block5063.1
    · exact block5064.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([78288553148236788897, 7094231003827130643, 508511350148826143, 15622298329600405, 63611228359198] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5035.2.1
    · exact block5061.2.1
    · exact block5062.2.1
    · exact block5063.2.1
    · exact block5064.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([76978021813573908761, 6930344753485693965, 496540641393882333, 15285275793870615, 64083727260708] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5035.2.2
    · exact block5061.2.2
    · exact block5062.2.2
    · exact block5063.2.2
    · exact block5064.2.2


theorem block5033 : Check 18 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
    243531366168148352340 238563894953278407705 233724053864858978297 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([150747508151507029076, 10252582955782095706, 431146227645917592, 10959877995105424, 4060550689947615] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5034.1
    · exact block5065.1
    · exact block5066.1
    · exact block5067.1
    · exact block5068.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([147747604908626621601, 10029117620178136876, 423149588978845393, 11213074419358406, 4308785394683292] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5034.2.1
    · exact block5065.2.1
    · exact block5066.2.1
    · exact block5067.2.1
    · exact block5068.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 21 1 start)))
      (fun i => ([144827909399952667481, 9810984768857010149, 415325188032651807, 11478333541386527, 4572195496388587] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5034.2.2
    · exact block5065.2.2
    · exact block5066.2.2
    · exact block5067.2.2
    · exact block5068.2.2


theorem block4866 : Check 19 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
    9055884525421817853974 8949064094081445680976 8846326579866617351163 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([6109240824549767298670, 243531366168148352340, 11726734596896111032, 443288378370020672, 77037531315747460, 19830704370660627] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4867.1
    · exact block5033.1
    · exact block5069.1
    · exact block5070.1
    · exact block5071.1
    · exact block5072.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([6058850732021574131942, 238563894953278407705, 11523334458740189596, 452594508254207890, 83875362767823497, 22607640491168037] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4867.2.1
    · exact block5033.2.1
    · exact block5069.2.1
    · exact block5070.2.1
    · exact block5071.2.1
    · exact block5072.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 20 1 (many cos48 48 21 1 start))
      (fun i => ([6010896304787065009201, 233724053864858978297, 11325613275478680230, 462871574338128352, 91384118533464754, 25773436940246916] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4867.2.2
    · exact block5033.2.2
    · exact block5069.2.2
    · exact block5070.2.2
    · exact block5071.2.2
    · exact block5072.2.2


theorem block5080 : Check 12 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    7704157454017219062 7744657185237947100 7785440611200808881 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([4840875297888741422, 323161192886082306, 10736413494172863, 520645307299469, 228627459130467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5081.1
    · exact block5082.1
    · exact block5083.1
    · exact block5084.1
    · exact block5085.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([4865704283746151212, 325014418953218463, 10779747623577793, 516147430806289, 225430569648744] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5081.2.1
    · exact block5082.2.1
    · exact block5083.2.1
    · exact block5084.2.1
    · exact block5085.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([4890719701678223673, 326878819740452006, 10823323104950429, 511691967676527, 222278382156875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5081.2.2
    · exact block5082.2.2
    · exact block5083.2.2
    · exact block5084.2.2
    · exact block5085.2.2


theorem block5079 : Check 13 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    10694435064149057622 10735523589478848380 10777100630245460985 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([7704157454017219062, 301452004864790825, 17043485496660677, 4880183151285358, 840753653282766] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5080.1
    · exact block5086.1
    · exact block5087.1
    · exact block5088.1
    · exact block5089.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([7744657185237947100, 302457127658913992, 16859248926836116, 4796679380689322, 818354283966516] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5080.2.1
    · exact block5086.2.1
    · exact block5087.2.1
    · exact block5088.2.1
    · exact block5089.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([7785440611200808881, 303471941147504746, 16677795355155707, 4714767952438940, 796551678926943] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5080.2.2
    · exact block5086.2.2
    · exact block5087.2.2
    · exact block5088.2.2
    · exact block5089.2.2


theorem block5078 : Check 14 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    17089618127183538950 17046201010290031108 17005156622045367201 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([10694435064149057622, 476833532767832376, 86839515863169342, 14779903174387716, 1463094912209450] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5079.1
    · exact block5090.1
    · exact block5091.1
    · exact block5092.1
    · exact block5093.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([10735523589478848380, 472683150351498264, 85227881218350285, 14411023500532837, 1411894796358687] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5079.2.1
    · exact block5090.2.1
    · exact block5091.2.1
    · exact block5092.2.1
    · exact block5093.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([10777100630245460985, 468620761412094433, 83651015977394924, 14052054208979245, 1362486397396046] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5079.2.2
    · exact block5090.2.2
    · exact block5091.2.2
    · exact block5092.2.2
    · exact block5093.2.2


theorem block5077 : Check 15 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    35666639693631405838 35249630448194824108 34844099821950571785 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([17089618127183538950, 1502031693665717591, 239831844970190976, 24466668416345902, 1366896782154617] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5078.1
    · exact block5094.1
    · exact block5095.1
    · exact block5096.1
    · exact block5097.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([17046201010290031108, 1474710805214770475, 234341456957398858, 23763058514206999, 1320634797152040] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5078.2.1
    · exact block5094.2.1
    · exact block5095.2.1
    · exact block5096.2.1
    · exact block5097.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([17005156622045367201, 1448015697870635032, 228992738341429689, 23080527509563218, 1275938527486801] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5078.2.2
    · exact block5094.2.2
    · exact block5095.2.2
    · exact block5096.2.2
    · exact block5097.2.2


theorem block5076 : Check 16 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    76821578071957594286 75493005360608952260 74198801137413721185 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([35666639693631405838, 3831526415862006377, 405837738626052007, 23639793855526548, 384245064252483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5077.1
    · exact block5098.1
    · exact block5099.1
    · exact block5100.1
    · exact block5101.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([35249630448194824108, 3749246091627209014, 396108508226233983, 23023914868695909, 377294135535710] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5077.2.1
    · exact block5098.2.1
    · exact block5099.2.1
    · exact block5100.2.1
    · exact block5101.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([34844099821950571785, 3669002919918028022, 386632152550925309, 22424337241546077, 370468947952709] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5077.2.2
    · exact block5098.2.2
    · exact block5099.2.2
    · exact block5100.2.2
    · exact block5101.2.2


theorem block5075 : Check 17 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    143247672793423208470 140481599901314667468 137784167992277115617 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([76821578071957594286, 6912185306160526174, 448717831395282341, 11065183870166357, 331152178081574] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5076.1
    · exact block5102.1
    · exact block5103.1
    · exact block5104.1
    · exact block5105.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([75493005360608952260, 6762229502451998571, 439072096336600960, 10863725408339758, 336812246526959] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5076.2.1
    · exact block5102.2.1
    · exact block5103.2.1
    · exact block5104.2.1
    · exact block5105.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([74198801137413721185, 6615885726372563607, 429645285456095663, 10666034000705562, 342569057125730] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5076.2.2
    · exact block5102.2.2
    · exact block5103.2.2
    · exact block5104.2.2
    · exact block5105.2.2


theorem block5074 : Check 18 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    225907141929807295046 221580202967988995308 217358954879935849513 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([143247672793423208470, 9214473686874081468, 347392512411597114, 15840047777089503, 6211113415390000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5075.1
    · exact block5106.1
    · exact block5107.1
    · exact block5108.1
    · exact block5109.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([140481599901314667468, 9030437509267179916, 342471242600122616, 16526519173238540, 6684034786894528] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5075.2.1
    · exact block5106.2.1
    · exact block5107.2.1
    · exact block5108.2.1
    · exact block5109.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([137784167992277115617, 8850446665819195822, 337673759686466817, 17248621549915612, 7192964939541508] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5075.2.2
    · exact block5106.2.2
    · exact block5107.2.2
    · exact block5108.2.2
    · exact block5109.2.2


theorem block5073 : Check 19 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
    324630276773985399766 320237784086346874100 316099784090146285473 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([225907141929807295046, 10327247195455476445, 501661295101001797, 113938538739548410, 26203309902793807] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5074.1
    · exact block5110.1
    · exact block5111.1
    · exact block5112.1
    · exact block5113.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([221580202967988995308, 10197085502405978741, 524051765568949636, 125507896743741013, 30462626853471574] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5074.2.1
    · exact block5110.2.1
    · exact block5111.2.1
    · exact block5112.2.1
    · exact block5113.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 2 (many cos48 48 21 1 start))
      (fun i => ([217358954879935849513, 10072697415522843527, 548500575761962550, 138393981755174986, 35414290723436687] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5074.2.2
    · exact block5110.2.2
    · exact block5111.2.2
    · exact block5112.2.2
    · exact block5113.2.2


theorem block4030 : Check 20 6 (many cos48 48 21 1 start)
    906658320295215638713693 944425664778972354516449 990325212781978811175818 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 6 (many cos48 48 21 1 start)
      (fun i => ([775503598677644698057949, 9055884525421817853974, 324630276773985399766, 15275110931677221095, 1986657050563395629, 422090114708787185, 69280669411639944] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4031.1
    · exact block4866.1
    · exact block5073.1
    · exact block5114.1
    · exact block5115.1
    · exact block5116.1
    · exact block5117.1
  · refine merge cos48 48 (charge 2240 4 2) 19 6 (many cos48 48 21 1 start)
      (fun i => ([814666597600834068328257, 8949064094081445680976, 320237784086346874100, 15767171789243011579, 2219117359753515707, 494964122432181930, 88472497709703400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4031.2.1
    · exact block4866.2.1
    · exact block5073.2.1
    · exact block5114.2.1
    · exact block5115.2.1
    · exact block5116.2.1
    · exact block5117.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 6 (many cos48 48 21 1 start)
      (fun i => ([861874639739335413135930, 8846326579866617351163, 316099784090146285473, 16331799079636561754, 2485700073112564367, 582189582039381284, 112980762418533786] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4031.2.2
    · exact block4866.2.2
    · exact block5073.2.2
    · exact block5114.2.2
    · exact block5115.2.2
    · exact block5116.2.2
    · exact block5117.2.2


theorem block5129 : Check 9 5 (many cos48 48 21 2 start)
    393252342058739070493 394725411648648066610 396389415909418067840 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 21 2 start)
      (fun i => ([263634872351602360987, 10648956970056271137, 552433981634687941, 12527434221867998, 301789442060035, 131339002257433] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5130.1
    · exact block5131.1
    · exact block5132.1
    · exact block5133.1
    · exact block5134.1
    · exact block5135.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 21 2 start)
      (fun i => ([266553497184107715056, 10527996997829273109, 546707254211521262, 12438743508615327, 303836136449915, 132748318173457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5130.2.1
    · exact block5131.2.1
    · exact block5132.2.1
    · exact block5133.2.1
    · exact block5134.2.1
    · exact block5135.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 21 2 start)
      (fun i => ([269645730383862965864, 10408521911051453672, 541041022574029717, 12350751723826987, 305898074537683, 134172756568843] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5130.2.2
    · exact block5131.2.2
    · exact block5132.2.2
    · exact block5133.2.2
    · exact block5134.2.2
    · exact block5135.2.2


theorem block5128 : Check 10 5 (many cos48 48 21 2 start)
    530879314082740768619 531061396271253136640 531448409820355006194 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 21 2 start)
      (fun i => ([393252342058739070493, 12371358046163258443, 313158021523770994, 13986096153031358, 3190632673397111, 404137353249888] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5129.1
    · exact block5136.1
    · exact block5137.1
    · exact block5138.1
    · exact block5139.1
    · exact block5140.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 21 2 start)
      (fun i => ([394725411648648066610, 12248146591091170219, 311320859488870738, 14122049182224024, 3234294972752507, 411774991887995] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5129.2.1
    · exact block5136.2.1
    · exact block5137.2.1
    · exact block5138.2.1
    · exact block5139.2.1
    · exact block5140.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 21 2 start)
      (fun i => ([396389415909418067840, 12126239411394879381, 309502907791971426, 14259628096779432, 3278592681041287, 419556971363437] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5129.2.2
    · exact block5136.2.2
    · exact block5137.2.2
    · exact block5138.2.2
    · exact block5139.2.2
    · exact block5140.2.2


theorem block5127 : Check 11 5 (many cos48 48 21 2 start)
    668140288519494582533 667787409396756537998 667652130216993218860 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 21 2 start)
      (fun i => ([530879314082740768619, 11547826546405157053, 411587399614008641, 60021539501322049, 6321406842043940, 368040021019332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5128.1
    · exact block5141.1
    · exact block5142.1
    · exact block5143.1
    · exact block5144.1
    · exact block5145.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 21 2 start)
      (fun i => ([531061396271253136640, 11472760083005447575, 415101320078320521, 60852373496157826, 6427250262708728, 374674737711889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5128.2.1
    · exact block5141.2.1
    · exact block5142.2.1
    · exact block5143.2.1
    · exact block5144.2.1
    · exact block5145.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 21 2 start)
      (fun i => ([531448409820355006194, 11398630103515112769, 418669293482260424, 61695628122375271, 6534895531279048, 381429059510078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5128.2.2
    · exact block5141.2.2
    · exact block5142.2.2
    · exact block5143.2.2
    · exact block5144.2.2
    · exact block5145.2.2


theorem block5126 : Check 12 5 (many cos48 48 21 2 start)
    860809493015686755933 861471147688726125996 862375168610502148374 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 21 2 start)
      (fun i => ([668140288519494582533, 14173982768013337916, 1067025855073853736, 98440258614473521, 4642791677734917, 53080928999055] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5127.1
    · exact block5146.1
    · exact block5147.1
    · exact block5148.1
    · exact block5149.1
    · exact block5150.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 21 2 start)
      (fun i => ([667787409396756537998, 14209521465534561639, 1080658120929959845, 99800648606559337, 4705459456936864, 53442323308804] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5127.2.1
    · exact block5146.2.1
    · exact block5147.2.1
    · exact block5148.2.1
    · exact block5149.2.1
    · exact block5150.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 21 2 start)
      (fun i => ([667652130216993218860, 14246608847082981329, 1094481803531888932, 101180470942357911, 4768978853937487, 53806178122722] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5127.2.2
    · exact block5146.2.2
    · exact block5147.2.2
    · exact block5148.2.2
    · exact block5149.2.2
    · exact block5150.2.2


theorem block5151 : Check 12 4 (many cos48 48 13 1 (many cos48 48 21 2 start))
    23930766730796988887 24142629855876292418 24357802619810539242 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 21 2 start))
      (fun i => ([12702435938214719295, 1117470002088267832, 90702562866236039, 3484040739115011, 13747714673853] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5152.1
    · exact block5153.1
    · exact block5154.1
    · exact block5155.1
    · exact block5156.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 21 2 start))
      (fun i => ([12774186361486474786, 1131292309942207029, 91878005067647097, 3525380278582398, 13795269624646] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5152.2.1
    · exact block5153.2.1
    · exact block5154.2.1
    · exact block5155.2.1
    · exact block5156.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 21 2 start))
      (fun i => ([12847383509318230050, 1145298617056629492, 93069074194102469, 3567215798613653, 13842989073569] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5152.2.2
    · exact block5153.2.2
    · exact block5154.2.2
    · exact block5155.2.2
    · exact block5156.2.2


theorem block5125 : Check 13 5 (many cos48 48 21 2 start)
    1171798137168938681075 1175416966281864196864 1179321563332799923074 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 21 2 start)
      (fun i => ([860809493015686755933, 23930766730796988887, 1644612177464207714, 72722535932603734, 922156200243320, 153574252686356] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5126.1
    · exact block5151.1
    · exact block5157.1
    · exact block5158.1
    · exact block5159.1
    · exact block5160.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 21 2 start)
      (fun i => ([861471147688726125996, 24142629855876292418, 1664019780850580098, 73497607300849803, 925777894658518, 151812022227409] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5126.2.1
    · exact block5151.2.1
    · exact block5157.2.1
    · exact block5158.2.1
    · exact block5159.2.1
    · exact block5160.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 21 2 start)
      (fun i => ([862375168610502148374, 24357802619810539242, 1683668030666707717, 74281124465012076, 929438748850126, 150070012971795] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5126.2.2
    · exact block5151.2.2
    · exact block5157.2.2
    · exact block5158.2.2
    · exact block5159.2.2
    · exact block5160.2.2


theorem block5162 : Check 12 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
    22137569008233007072 22345365608449233829 22555939928995407604 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
      (fun i => ([11598098044076924808, 1078947576112140494, 76438265406824025, 2292859743347012, 29606754833] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5163.1
    · exact block5164.1
    · exact block5165.1
    · exact block5166.1
    · exact block5167.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
      (fun i => ([11684004446313856013, 1091403344138230295, 77334734797097038, 2315634383341297, 29602017815] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5163.2.1
    · exact block5164.2.1
    · exact block5165.2.1
    · exact block5166.2.1
    · exact block5167.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
      (fun i => ([11771198593735639988, 1104012247518746524, 78241935050919926, 2338638760350385, 29597281555] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5163.2.2
    · exact block5164.2.2
    · exact block5165.2.2
    · exact block5166.2.2
    · exact block5167.2.2


theorem block5161 : Check 13 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
    35116347818845539120 35461111530940584429 35810179354729364644 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
      (fun i => ([22137569008233007072, 1458609790608212021, 53381509880097129, 760000223970829, 276515091089891] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5162.1
    · exact block5168.1
    · exact block5169.1
    · exact block5170.1
    · exact block5171.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
      (fun i => ([22345365608449233829, 1474286276472793690, 53870758447304309, 756289187272518, 272265873811068] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5162.2.1
    · exact block5168.2.1
    · exact block5169.2.1
    · exact block5170.2.1
    · exact block5171.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 21 2 start))
      (fun i => ([22555939928995407604, 1490139154950663988, 54364693645352162, 752632105303087, 268081954405904] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5162.2.2
    · exact block5168.2.2
    · exact block5169.2.2
    · exact block5170.2.2
    · exact block5171.2.2


theorem block5124 : Check 14 5 (many cos48 48 21 2 start)
    1585493151581757089027 1593076930931026197746 1600995656545949831602 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 21 2 start)
      (fun i => ([1171798137168938681075, 35116347818845539120, 1479357604889659786, 36205114346370690, 5333960989897410, 1065812558599291] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5125.1
    · exact block5161.1
    · exact block5172.1
    · exact block5173.1
    · exact block5174.1
    · exact block5175.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 21 2 start)
      (fun i => ([1175416966281864196864, 35461111530940584429, 1492693892710725020, 36122574187918134, 5227537803072743, 1033896001496426] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5125.2.1
    · exact block5161.2.1
    · exact block5172.2.1
    · exact block5173.2.1
    · exact block5174.2.1
    · exact block5175.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 21 2 start)
      (fun i => ([1179321563332799923074, 35810179354729364644, 1506168625473488269, 36044794896937838, 5123464105659834, 1002935209653674] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5125.2.2
    · exact block5161.2.2
    · exact block5172.2.2
    · exact block5173.2.2
    · exact block5174.2.2
    · exact block5175.2.2


theorem block5178 : Check 12 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
    19568624260699270871 19746380150964414862 19926216751803286769 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([10436653418197876599, 959350037713540520, 58969559329722590, 1301160454780744, 16498895421509] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5179.1
    · exact block5180.1
    · exact block5181.1
    · exact block5182.1
    · exact block5183.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([10519368931313415902, 969376340457768865, 59573896178104111, 1311375064465937, 16436603214962] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5179.2.1
    · exact block5180.2.1
    · exact block5181.2.1
    · exact block5182.2.1
    · exact block5183.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([10603124511893034433, 979513483338034457, 60184537549806225, 1321671227234599, 16374546195007] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5179.2.2
    · exact block5180.2.2
    · exact block5181.2.2
    · exact block5182.2.2
    · exact block5183.2.2


theorem block5177 : Check 13 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
    29986597054778676103 30260229006848189718 30536900513317410257 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([19568624260699270871, 1189437220636694098, 35847310176470192, 1105549129495103, 422625787920284] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5178.1
    · exact block5184.1
    · exact block5185.1
    · exact block5186.1
    · exact block5187.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([19746380150964414862, 1200723600866000835, 36102717866273626, 1092532439545194, 414611381234684] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5178.2.1
    · exact block5184.2.1
    · exact block5185.2.1
    · exact block5186.2.1
    · exact block5187.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([19926216751803286769, 1212122125022209898, 36360364605667944, 1079688360182456, 406748954660941] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5178.2.2
    · exact block5184.2.2
    · exact block5185.2.2
    · exact block5186.2.2
    · exact block5187.2.2


theorem block5176 : Check 14 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
    40247290612915411991 40570741446359711590 40898283456824817857 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([29986597054778676103, 1138901266072668901, 36675708875127903, 7774864737794780, 1279421558930128] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5177.1
    · exact block5188.1
    · exact block5189.1
    · exact block5190.1
    · exact block5191.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([30260229006848189718, 1147007587567973944, 36303227070225132, 7605443973450881, 1237505133243685] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5177.2.1
    · exact block5188.2.1
    · exact block5189.2.1
    · exact block5190.2.1
    · exact block5191.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 21 2 start))
      (fun i => ([30536900513317410257, 1155200893915061006, 35939182973238858, 7440125288892823, 1196961974038539] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5177.2.2
    · exact block5188.2.2
    · exact block5189.2.2
    · exact block5190.2.2
    · exact block5191.2.2


theorem block5123 : Check 15 5 (many cos48 48 21 2 start)
    2051456271398365896809 2061822427789255296702 2072582394561608265732 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 21 2 start)
      (fun i => ([1585493151581757089027, 40247290612915411991, 1285924002993835658, 128893371030821199, 20992997905666638, 1948251649444831] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5124.1
    · exact block5176.1
    · exact block5192.1
    · exact block5193.1
    · exact block5194.1
    · exact block5195.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 21 2 start)
      (fun i => ([1593076930931026197746, 40570741446359711590, 1281750946856156576, 125976574449233022, 20376064760162523, 1869793238564888] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5124.2.1
    · exact block5176.2.1
    · exact block5192.2.1
    · exact block5193.2.1
    · exact block5194.2.1
    · exact block5195.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 21 2 start)
      (fun i => ([1600995656545949831602, 40898283456824817857, 1277831330067857157, 123136601187397204, 19778729094823338, 1794494441197685] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5124.2.2
    · exact block5176.2.2
    · exact block5192.2.2
    · exact block5193.2.2
    · exact block5194.2.2
    · exact block5195.2.2


theorem block5199 : Check 12 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
    16421591367581486018 16558076045622255528 16695961561736381800 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([9063030124048207090, 791352524031037870, 41913254059097712, 652578377194047, 58777862276336] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5200.1
    · exact block5201.1
    · exact block5202.1
    · exact block5203.1
    · exact block5204.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([9132297618675947464, 798650767083698252, 42276905521389308, 656025085450042, 58359689311082] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5200.2.1
    · exact block5201.2.1
    · exact block5202.2.1
    · exact block5203.2.1
    · exact block5204.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([9202321270102459304, 806019873148482524, 42643767321435578, 659493089651667, 57944491422193] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5200.2.2
    · exact block5201.2.2
    · exact block5202.2.2
    · exact block5203.2.2
    · exact block5204.2.2


theorem block5198 : Check 13 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
    24249049402003219794 24445090069491604536 24643081454565918400 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([16421591367581486018, 899681448245068549, 23346436908244541, 1892538386699429, 570670893058417] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5199.1
    · exact block5205.1
    · exact block5206.1
    · exact block5207.1
    · exact block5208.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([16558076045622255528, 906988300681266887, 23436676254693775, 1865548320095258, 558115128969691] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5199.2.1
    · exact block5205.2.1
    · exact block5206.2.1
    · exact block5207.2.1
    · exact block5208.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([16695961561736381800, 914358070722601472, 23528109902005407, 1838978736873398, 545835613790395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5199.2.2
    · exact block5205.2.2
    · exact block5206.2.2
    · exact block5207.2.2
    · exact block5208.2.2


theorem block5197 : Check 14 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
    32437458483437377698 32637589312840328720 32840740494979100472 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([24249049402003219794, 844590732090083334, 44967583820653606, 10293427610855801, 1441970591901191] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5198.1
    · exact block5209.1
    · exact block5210.1
    · exact block5211.1
    · exact block5212.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([24445090069491604536, 848256127107129271, 44269811656309526, 10053276410022057, 1391868851222223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5198.2.1
    · exact block5209.2.1
    · exact block5210.2.1
    · exact block5211.2.1
    · exact block5212.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([24643081454565918400, 851982988585774760, 43586700688854155, 9819318393858113, 1343507911939041] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5198.2.2
    · exact block5209.2.2
    · exact block5210.2.2
    · exact block5211.2.2
    · exact block5212.2.2


theorem block5196 : Check 15 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
    47014053634238577634 47002030327306090272 46999200964661454264 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([32437458483437377698, 1222970626247675077, 166471547385197885, 23942237286395774, 1960088150649082] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5197.1
    · exact block5213.1
    · exact block5214.1
    · exact block5215.1
    · exact block5216.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([32637589312840328720, 1211283398065501792, 162548567861548460, 23216046997900250, 1880918583236011] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5197.2.1
    · exact block5213.2.1
    · exact block5214.2.1
    · exact block5215.2.1
    · exact block5216.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 21 2 start))
      (fun i => ([32840740494979100472, 1199948994625771642, 158731660465755250, 22513422302034639, 1804946739559138] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5197.2.2
    · exact block5213.2.2
    · exact block5214.2.2
    · exact block5215.2.2
    · exact block5216.2.2


theorem block5122 : Check 16 5 (many cos48 48 21 2 start)
    2670646922685310155781 2677574330889693017398 2685082244130522526660 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 21 2 start)
      (fun i => ([2051456271398365896809, 47014053634238577634, 2906012665642258745, 376686240856868711, 32872778535693415, 1402711483223836] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5123.1
    · exact block5196.1
    · exact block5217.1
    · exact block5218.1
    · exact block5219.1
    · exact block5220.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 21 2 start)
      (fun i => ([2061822427789255296702, 47002030327306090272, 2845457497891682113, 366551720991229662, 31822675820443509, 1354630211739993] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5123.2.1
    · exact block5196.2.1
    · exact block5217.2.1
    · exact block5218.2.1
    · exact block5219.2.1
    · exact block5220.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 21 2 start)
      (fun i => ([2072582394561608265732, 46999200964661454264, 2786593493115180622, 356720632760957428, 30807340894132780, 1308197040164899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5123.2.2
    · exact block5196.2.2
    · exact block5217.2.2
    · exact block5218.2.2
    · exact block5219.2.2
    · exact block5220.2.2


theorem block5225 : Check 12 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
    13180227632945723483 13276945049634655569 13374531849748823597 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([7578091075342404371, 614901655110462088, 27892046219712755, 364668302053159, 115301361300950] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5226.1
    · exact block5227.1
    · exact block5228.1
    · exact block5229.1
    · exact block5230.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([7630742595411568769, 619813488296749661, 28091435407049955, 364801025083739, 114154079825684] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5226.2.1
    · exact block5227.2.1
    · exact block5228.2.1
    · exact block5229.2.1
    · exact block5230.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([7683898553372981997, 624766509943888788, 28292282794863684, 364941822560709, 113018214128762] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5226.2.2
    · exact block5227.2.2
    · exact block5228.2.2
    · exact block5229.2.2
    · exact block5230.2.2


theorem block5224 : Check 13 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
    18839336688345429219 18968315313138296513 19098484088293912365 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([13180227632945723483, 643735892743605595, 16866295604377514, 2914790992472011, 697344199168518] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5225.1
    · exact block5231.1
    · exact block5232.1
    · exact block5233.1
    · exact block5234.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([13276945049634655569, 648051966515393787, 16843507577763281, 2869496577984000, 680403688667744] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5225.2.1
    · exact block5231.2.1
    · exact block5232.2.1
    · exact block5233.2.1
    · exact block5234.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([13374531849748823597, 652400563127524972, 16821924605792386, 2824985862190328, 663874712236327] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5225.2.2
    · exact block5231.2.2
    · exact block5232.2.2
    · exact block5233.2.2
    · exact block5234.2.2


theorem block5223 : Check 14 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
    25781934207711019211 25877507272323513849 25975569537821307637 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([18839336688345429219, 639865934375389133, 58359310379069544, 12455663270459863, 1529085663130766] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5224.1
    · exact block5235.1
    · exact block5236.1
    · exact block5237.1
    · exact block5238.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([18968315313138296513, 640132851240714539, 57320257193085812, 12151640753130468, 1474404532829160] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5224.2.1
    · exact block5235.2.1
    · exact block5236.2.1
    · exact block5237.2.1
    · exact block5238.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([19098484088293912365, 640459078833862764, 56303414393251591, 11855750376090257, 1421678836472922] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5224.2.2
    · exact block5235.2.2
    · exact block5236.2.2
    · exact block5237.2.2
    · exact block5238.2.2


theorem block5222 : Check 15 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
    41590422768931963715 41398220551774762025 41216228127197338061 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([25781934207711019211, 1267849867018859777, 200724276793145718, 25581109630862297, 1856967115435972] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5223.1
    · exact block5239.1
    · exact block5240.1
    · exact block5241.1
    · exact block5242.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([25877507272323513849, 1249491373620665750, 195943644216525856, 24799752297055628, 1783922236470096] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5223.2.1
    · exact block5239.2.1
    · exact block5240.2.1
    · exact block5241.2.1
    · exact block5242.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([25975569537821307637, 1231601251928977263, 191292942381943120, 24043685839198469, 1713750620201652] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5223.2.2
    · exact block5239.2.2
    · exact block5240.2.2
    · exact block5241.2.2
    · exact block5242.2.2


theorem block5221 : Check 16 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
    78949243672588501843 77878085886592093313 76841669464177097133 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([41590422768931963715, 3308464016251494635, 410931084851158265, 31604994419651421, 1087682236746076] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5222.1
    · exact block5243.1
    · exact block5244.1
    · exact block5245.1
    · exact block5246.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([41398220551774762025, 3235181923596819570, 400054880716444293, 30631758574537239, 1054783403932503] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5222.2.1
    · exact block5243.2.1
    · exact block5244.2.1
    · exact block5245.2.1
    · exact block5246.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 21 2 start))
      (fun i => ([41216228127197338061, 3163887576267083751, 389496502279719159, 29689331177412660, 1022879653289008] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5222.2.2
    · exact block5243.2.2
    · exact block5244.2.2
    · exact block5245.2.2
    · exact block5246.2.2


theorem block5121 : Check 17 5 (many cos48 48 21 2 start)
    3776571953947181187483 3765088523518642569288 3754743618765123667542 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 21 2 start)
      (fun i => ([2670646922685310155781, 78949243672588501843, 6756723963634094099, 554758590668641566, 22278286305738292, 21432270995646] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5122.1
    · exact block5221.1
    · exact block5247.1
    · exact block5248.1
    · exact block5249.1
    · exact block5250.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 21 2 start)
      (fun i => ([2677574330889693017398, 77878085886592093313, 6593524843892646593, 540669170841380713, 21726543222718643, 21340068587705] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5122.2.1
    · exact block5221.2.1
    · exact block5247.2.1
    · exact block5248.2.1
    · exact block5249.2.1
    · exact block5250.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 21 2 start)
      (fun i => ([2685082244130522526660, 76841669464177097133, 6434797605596955152, 526962503679265930, 21188694127498465, 21248262837871] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5122.2.2
    · exact block5221.2.2
    · exact block5247.2.2
    · exact block5248.2.2
    · exact block5249.2.2
    · exact block5250.2.2


theorem block5256 : Check 12 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
    10316692115023030953 10382116035593113538 10448058578739128976 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([6185394311057642065, 460843595807796874, 17941449575113547, 350068784248311, 172002912771426] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5257.1
    · exact block5258.1
    · exact block5259.1
    · exact block5260.1
    · exact block5261.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([6223160863452933810, 464004965089938237, 18044115082510259, 348064119114392, 169914851797942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5257.2.1
    · exact block5258.2.1
    · exact block5259.2.1
    · exact block5260.2.1
    · exact block5261.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([6261248138147537920, 467189077869960480, 18147405400177282, 346076681251925, 167852139224428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5257.2.2
    · exact block5258.2.2
    · exact block5259.2.2
    · exact block5260.2.2
    · exact block5261.2.2


theorem block5255 : Check 13 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
    14425290672701991313 14504668917787436786 14584791315753158632 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([10316692115023030953, 450490917370214362, 15286248994685995, 3913857953114423, 784861771570003] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5256.1
    · exact block5262.1
    · exact block5263.1
    · exact block5264.1
    · exact block5265.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([10382116035593113538, 452850090686693295, 15180464500934967, 3849581896803869, 764649248788367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5256.2.1
    · exact block5262.2.1
    · exact block5263.2.1
    · exact block5264.2.1
    · exact block5265.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([10448058578739128976, 455226271974995746, 15076486138942021, 3786486804468723, 744957258528503] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5256.2.2
    · exact block5262.2.2
    · exact block5263.2.2
    · exact block5264.2.2
    · exact block5265.2.2


theorem block5254 : Check 14 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
    20849290270274517889 20867119683660213986 20887284801548140656 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([14425290672701991313, 526614061205040074, 72553068678509822, 13915406530501436, 1532528166995269] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5255.1
    · exact block5266.1
    · exact block5267.1
    · exact block5268.1
    · exact block5269.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([14504668917787436786, 524443777207778533, 71210864253784519, 13568662242842155, 1477663396798220] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5255.2.1
    · exact block5266.2.1
    · exact block5267.2.1
    · exact block5268.2.1
    · exact block5269.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([14584791315753158632, 522343827340528716, 69897705800589327, 13231303848145326, 1424762794747376] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5255.2.2
    · exact block5266.2.2
    · exact block5267.2.2
    · exact block5268.2.2
    · exact block5269.2.2


theorem block5253 : Check 15 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
    38049424203254125473 37726903865096836746 37415430937963412384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([20849290270274517889, 1369336897590842254, 224862139862816000, 25695371943262853, 1655968335054641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5254.1
    · exact block5270.1
    · exact block5271.1
    · exact block5272.1
    · exact block5273.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([20867119683660213986, 1345896378370656459, 219563537983938208, 24924313897978219, 1594387382596943] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5254.2.1
    · exact block5270.2.1
    · exact block5271.2.1
    · exact block5272.2.1
    · exact block5273.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([20887284801548140656, 1323017779764289722, 214406674676193958, 24177567585734646, 1535096458049393] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5254.2.2
    · exact block5270.2.2
    · exact block5271.2.2
    · exact block5272.2.2
    · exact block5273.2.2


theorem block5252 : Check 16 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
    78003493224368152129 76754873969429666738 75542047977049168864 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([38049424203254125473, 3619707649648654091, 419765349816775647, 28444108778407049, 739246713322052] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5253.1
    · exact block5274.1
    · exact block5275.1
    · exact block5276.1
    · exact block5277.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([37726903865096836746, 3539367610388846715, 409064083537241024, 27623718852947208, 720763314622565] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5253.2.1
    · exact block5274.2.1
    · exact block5275.2.1
    · exact block5276.2.1
    · exact block5277.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([37415430937963412384, 3461127268197017732, 398661469398892288, 26827492344671762, 702742056668958] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5253.2.2
    · exact block5274.2.2
    · exact block5275.2.2
    · exact block5276.2.2
    · exact block5277.2.2


theorem block5251 : Check 17 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
    146949508390915242585 144095718373068441954 141319153980511422416 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([78003493224368152129, 6999573278484892495, 517186105853175396, 16764473285601818, 31203315780176] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5252.1
    · exact block5278.1
    · exact block5279.1
    · exact block5280.1
    · exact block5281.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([76754873969429666738, 6837204340958581710, 504918099992872046, 16396044344661678, 31366069501171] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5252.2.1
    · exact block5278.2.1
    · exact block5279.2.1
    · exact block5280.2.1
    · exact block5281.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 21 2 start))
      (fun i => ([75542047977049168864, 6679053958135622367, 492959303639132315, 16035830508875043, 31529672131105] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5252.2.2
    · exact block5278.2.2
    · exact block5279.2.2
    · exact block5280.2.2
    · exact block5281.2.2


theorem block5120 : Check 18 5 (many cos48 48 21 2 start)
    5683005184827457609757 5633552918784837168228 5586237704775299822438 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 21 2 start)
      (fun i => ([3776571953947181187483, 146949508390915242585, 10028807392093805317, 435730419735217733, 10159586150616043, 3582838015783802] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5121.1
    · exact block5251.1
    · exact block5282.1
    · exact block5283.1
    · exact block5284.1
    · exact block5285.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 21 2 start)
      (fun i => ([3765088523518642569288, 144095718373068441954, 9809058941997384731, 427455804412068917, 10339584175004630, 3788211520278325] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5121.2.1
    · exact block5251.2.1
    · exact block5282.2.1
    · exact block5283.2.1
    · exact block5284.2.1
    · exact block5285.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 21 2 start)
      (fun i => ([3754743618765123667542, 141319153980511422416, 9594586137429978630, 419358093969840040, 10528521944921170, 4005357333809023] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5121.2.2
    · exact block5251.2.2
    · exact block5282.2.2
    · exact block5283.2.2
    · exact block5284.2.2
    · exact block5285.2.2


theorem block5292 : Check 12 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    8093792419625865422 8137769994241005123 8182061440612401063 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([5043982725969158902, 343691239925162097, 11731009875860366, 476713595563556, 217543886045448] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5293.1
    · exact block5294.1
    · exact block5295.1
    · exact block5296.1
    · exact block5297.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([5070643883591337843, 345724241840231445, 11782129723761777, 472745146817049, 214576116211719] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5293.2.1
    · exact block5294.2.1
    · exact block5295.2.1
    · exact block5296.2.1
    · exact block5297.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([5097509276335504303, 347769876184765671, 11833531420726954, 468813105322843, 211648833187095] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5293.2.2
    · exact block5294.2.2
    · exact block5295.2.2
    · exact block5296.2.2
    · exact block5297.2.2


theorem block5291 : Check 13 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    11228831540155494998 11275430800508613819 11322545548790607831 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([8093792419625865422, 322243190177311390, 16418572071771703, 4682001562721925, 826488711344749] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5292.1
    · exact block5298.1
    · exact block5299.1
    · exact block5300.1
    · exact block5301.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([8137769994241005123, 323437888861518562, 16249889246478713, 4602683806853039, 804654477542115] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5292.2.1
    · exact block5298.2.1
    · exact block5299.2.1
    · exact block5300.2.1
    · exact block5301.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([8182061440612401063, 324642972214726903, 16083762219747029, 4524865131086080, 783397061981768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5292.2.2
    · exact block5298.2.2
    · exact block5299.2.2
    · exact block5300.2.2
    · exact block5301.2.2


theorem block5290 : Check 14 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    17549496274549133110 17516284829107113619 17485393382002112215 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([11228831540155494998, 477973601039278743, 83683379578428941, 14533334107385964, 1463007797547671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5291.1
    · exact block5302.1
    · exact block5303.1
    · exact block5304.1
    · exact block5305.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([11275430800508613819, 474188788410735284, 82135424624923351, 14172016708685569, 1411812227282431] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5291.2.1
    · exact block5302.2.1
    · exact block5303.2.1
    · exact block5304.2.1
    · exact block5305.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([11322545548790607831, 470487311986791054, 80620772292824594, 13820383490319248, 1362408162448110] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5291.2.2
    · exact block5302.2.2
    · exact block5303.2.2
    · exact block5304.2.2
    · exact block5305.2.2


theorem block5289 : Check 15 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    35716865286054395726 35320095230200251203 34934536768143965999 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([17549496274549133110, 1464251253550623707, 235367714639204618, 24444082785688944, 1395198913582245] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5290.1
    · exact block5306.1
    · exact block5307.1
    · exact block5308.1
    · exact block5309.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([17516284829107113619, 1437894044863466491, 229976420223914549, 23739498069417885, 1347501161880260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5290.2.1
    · exact block5306.2.1
    · exact block5307.2.1
    · exact block5308.2.1
    · exact block5309.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([17485393382002112215, 1412142224394728783, 224724479560026940, 23056098020145053, 1301434056170954] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5290.2.2
    · exact block5306.2.2
    · exact block5307.2.2
    · exact block5308.2.2
    · exact block5309.2.2


theorem block5288 : Check 16 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    76263446364378678670 74966003471594088307 73702501473201443567 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([35716865286054395726, 3759448651435558494, 403929167255512060, 24061196740967644, 420847312285059] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5289.1
    · exact block5310.1
    · exact block5311.1
    · exact block5312.1
    · exact block5313.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([35320095230200251203, 3678598041754197671, 394200802839910545, 23428078334676597, 412883280796972] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5289.2.1
    · exact block5310.2.1
    · exact block5311.2.1
    · exact block5312.2.1
    · exact block5313.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([34934536768143965999, 3599757377049701663, 384726829818150967, 22811895427472957, 405069959069152] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5289.2.2
    · exact block5310.2.2
    · exact block5311.2.2
    · exact block5312.2.2
    · exact block5313.2.2


theorem block5287 : Check 17 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    142302542594327169982 139567354014272599587 136900617261694136071 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([76263446364378678670, 6849105576368483028, 452972236776867098, 11578633457570932, 275104107096682] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5288.1
    · exact block5314.1
    · exact block5315.1
    · exact block5316.1
    · exact block5317.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([74966003471594088307, 6699712456375269626, 443149050409829816, 11362609240926213, 279386633174992] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5288.2.1
    · exact block5314.2.1
    · exact block5315.2.1
    · exact block5316.2.1
    · exact block5317.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([73702501473201443567, 6553941195997555363, 433551005801209628, 11150697127584418, 283735825032322] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5288.2.2
    · exact block5314.2.2
    · exact block5315.2.2
    · exact block5316.2.2
    · exact block5317.2.2


theorem block5286 : Check 18 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
    225052100064423623222 220732595753791039363 216518872338714871983 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([142302542594327169982, 9213465332037850919, 353217407748488034, 14732725685916940, 5823112867536937] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5287.1
    · exact block5318.1
    · exact block5319.1
    · exact block5320.1
    · exact block5321.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([139567354014272599587, 9027891760083620851, 347975508455345095, 15333272975227175, 6251920044620068] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5287.2.1
    · exact block5318.2.1
    · exact block5319.2.1
    · exact block5320.2.1
    · exact block5321.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 21 2 start))
      (fun i => ([136900617261694136071, 8846426219727600593, 342858236965086092, 15964086462449483, 6712304077467594] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5287.2.2
    · exact block5318.2.2
    · exact block5319.2.2
    · exact block5320.2.2
    · exact block5321.2.2


theorem block5119 : Check 19 5 (many cos48 48 21 2 start)
    8395227532358611328745 8299651430504690376010 8207752053424359626188 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 21 2 start)
      (fun i => ([5683005184827457609757, 225052100064423623222, 10341317070061645484, 483354882978249613, 107234128644790152, 25048223581515194] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5120.1
    · exact block5286.1
    · exact block5322.1
    · exact block5323.1
    · exact block5324.1
    · exact block5325.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 21 2 start)
      (fun i => ([5633552918784837168228, 220732595753791039363, 10203700121289738391, 503314626560114956, 117883293504168847, 29022366412830446] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5120.2.1
    · exact block5286.2.1
    · exact block5322.2.1
    · exact block5323.2.1
    · exact block5324.2.1
    · exact block5325.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 21 2 start)
      (fun i => ([5586237704775299822438, 216518872338714871983, 10071610601347163344, 525098494470582229, 129715702459574200, 33627045425376120] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5120.2.2
    · exact block5286.2.2
    · exact block5322.2.2
    · exact block5323.2.2
    · exact block5324.2.2
    · exact block5325.2.2


theorem block5333 : Check 12 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    6542403032449773068 6573043181170185488 6603886702528832898 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([4209847835490568644, 263825060653893323, 8244190327820962, 629629975922726, 246624039426720] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5334.1
    · exact block5335.1
    · exact block5336.1
    · exact block5337.1
    · exact block5338.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([4229179554419981656, 265193739088379699, 8269139087065448, 623927588798832, 243043319502054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5334.2.1
    · exact block5335.2.1
    · exact block5336.2.1
    · exact block5337.2.1
    · exact block5338.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([4248648221692232994, 266569918366245042, 8294245461672566, 618281544408365, 239514587839394] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5334.2.2
    · exact block5335.2.2
    · exact block5336.2.2
    · exact block5337.2.2
    · exact block5338.2.2


theorem block5332 : Check 13 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    9118789656356808732 9145559967385706000 9172735104498725226 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([6542403032449773068, 245210280856136768, 18222332678367412, 5128930955555669, 827662637458889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5333.1
    · exact block5339.1
    · exact block5340.1
    · exact block5341.1
    · exact block5342.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([6573043181170185488, 245754707109493783, 18011150972881291, 5041218524374616, 805782075651972] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5333.2.1
    · exact block5339.2.1
    · exact block5340.2.1
    · exact block5341.2.1
    · exact block5342.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([6603886702528832898, 246307106602232357, 17803098606641852, 4955171975587865, 784479960863584] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5333.2.2
    · exact block5339.2.2
    · exact block5340.2.2
    · exact block5341.2.2
    · exact block5342.2.2


theorem block5331 : Check 14 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    15441922861626261132 15380039908285864504 15320431830630894786 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([9118789656356808732, 460593948169904157, 89823962885349457, 14408255264085306, 1346396388193899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5332.1
    · exact block5343.1
    · exact block5344.1
    · exact block5345.1
    · exact block5346.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([9145559967385706000, 455897985388993925, 88193355279253814, 14057402660070706, 1301165372740811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5332.2.1
    · exact block5343.2.1
    · exact block5344.2.1
    · exact block5345.2.1
    · exact block5346.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([9172735104498725226, 451293108296881791, 86597085113445652, 13715704855372539, 1257453853906146] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5332.2.2
    · exact block5343.2.2
    · exact block5344.2.2
    · exact block5345.2.2
    · exact block5346.2.2


theorem block5330 : Check 15 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    33855012414510987156 33433651905782174752 33022920774711564906 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([15441922861626261132, 1510814497613754056, 233127529570537711, 22298584519584217, 1122384853443348] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5331.1
    · exact block5347.1
    · exact block5348.1
    · exact block5349.1
    · exact block5350.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([15380039908285864504, 1483739943377505587, 228006199299314468, 21691785881205284, 1087907443384327] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5331.2.1
    · exact block5347.2.1
    · exact block5348.2.1
    · exact block5349.2.1
    · exact block5350.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([15320431830630894786, 1457260552919801167, 223011052550198314, 21102107304839026, 1054489110165776] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5331.2.2
    · exact block5347.2.2
    · exact block5348.2.2
    · exact block5349.2.2
    · exact block5350.2.2


theorem block5329 : Check 16 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    73099132975827371580 71855656618365735448 70642209644701210682 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([33855012414510987156, 3715738249027017082, 370657789183479315, 19358798273772372, 184130246001769] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5330.1
    · exact block5351.1
    · exact block5352.1
    · exact block5353.1
    · exact block5354.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([33433651905782174752, 3639735763993442707, 362346427385348696, 18902976734891720, 181817991944706] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5330.2.1
    · exact block5351.2.1
    · exact block5352.2.1
    · exact block5353.2.1
    · exact block5354.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([33022920774711564906, 3565511925498322442, 354235979298641866, 18458043951363747, 179534774501347] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5330.2.2
    · exact block5351.2.2
    · exact block5352.2.2
    · exact block5353.2.2
    · exact block5354.2.2


theorem block5328 : Check 17 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    133520497444824857612 131062906172796463504 128662193871812079802 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([73099132975827371580, 6386361975614540297, 377890804165573773, 7779841234664586, 758402787382897] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5329.1
    · exact block5355.1
    · exact block5356.1
    · exact block5357.1
    · exact block5358.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([71855656618365735448, 6257105513294681125, 370515644014235952, 7674384646221614, 778105190782785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5329.2.1
    · exact block5355.2.1
    · exact block5356.2.1
    · exact block5357.2.1
    · exact block5358.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([70642209644701210682, 6130742039508003692, 363292083924571612, 7570774557177194, 798319439215668] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5329.2.2
    · exact block5355.2.2
    · exact block5356.2.2
    · exact block5357.2.2
    · exact block5358.2.2


theorem block5327 : Check 18 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    206053976921780599924 202423836295756237296 198881309417974323978 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([133520497444824857612, 8094008343489404767, 286838161850083778, 23777581911624420, 8525888966657004] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5328.1
    · exact block5359.1
    · exact block5360.1
    · exact block5361.1
    · exact block5362.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([131062906172796463504, 7947105552483912510, 284684992602359912, 25093299094169889, 9291269351149961] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5328.2.1
    · exact block5359.2.1
    · exact block5360.2.1
    · exact block5361.2.1
    · exact block5362.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([128662193871812079802, 7803211499302368888, 282656694086545998, 26489285952046602, 10125358950043616] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5328.2.2
    · exact block5359.2.2
    · exact block5360.2.2
    · exact block5361.2.2
    · exact block5362.2.2


theorem block5326 : Check 19 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
    299472633999101335732 296996379668466818752 294846213783289232538 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([206053976921780599924, 9155223874222786538, 612843695236696082, 154585599793542605, 32617387779023386] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5327.1
    · exact block5363.1
    · exact block5364.1
    · exact block5365.1
    · exact block5366.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([202423836295756237296, 9100446592222016029, 651935872336276627, 172036241080148983, 38584374018690420] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5327.2.1
    · exact block5363.2.1
    · exact block5364.2.1
    · exact block5365.2.1
    · exact block5366.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 1 (many cos48 48 21 2 start))
      (fun i => ([198881309417974323978, 9053048517691727798, 694803385248945542, 191717116234022778, 45642953644854017] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5327.2.2
    · exact block5363.2.2
    · exact block5364.2.2
    · exact block5365.2.2
    · exact block5366.2.2


theorem block5118 : Check 20 5 (many cos48 48 21 2 start)
    12300262934333228053713 12250796655593432946658 12219481462427118148384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 5 (many cos48 48 21 2 start)
      (fun i => ([8395227532358611328745, 299472633999101335732, 16396377841216838272, 2616254888210409160, 531185507902972804, 83084895183102489] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5119.1
    · exact block5326.1
    · exact block5367.1
    · exact block5368.1
    · exact block5369.1
    · exact block5370.1
  · refine merge cos48 48 (charge 2240 4 2) 19 5 (many cos48 48 21 2 start)
      (fun i => ([8299651430504690376010, 296996379668466818752, 17267635838552308093, 2955485199957739830, 632031662938797043, 108582682195597174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5119.2.1
    · exact block5326.2.1
    · exact block5367.2.1
    · exact block5368.2.1
    · exact block5369.2.1
    · exact block5370.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 5 (many cos48 48 21 2 start)
      (fun i => ([8207752053424359626188, 294846213783289232538, 18259760343380683260, 3349398065071354227, 754800475588341118, 141905443183226213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5119.2.2
    · exact block5326.2.2
    · exact block5367.2.2
    · exact block5368.2.2
    · exact block5369.2.2
    · exact block5370.2.2


theorem block5379 : Check 12 4 (many cos48 48 21 3 start)
    5551836218543610744 5574759341691536636 5597828635670822980 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 21 3 start)
      (fun i => ([3656644838140931992, 214116185309072218, 6427888311721166, 744651147697829, 260233857653906] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5380.1
    · exact block5381.1
    · exact block5382.1
    · exact block5383.1
    · exact block5384.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 21 3 start)
      (fun i => ([3671555513643992884, 215117356995731431, 6439802809356630, 737751542520555, 256353456029714] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5380.2.1
    · exact block5381.2.1
    · exact block5382.2.1
    · exact block5383.2.1
    · exact block5384.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 21 3 start)
      (fun i => ([3686566429988409884, 216123520749652147, 6451834486637310, 730922417240447, 252530915887886] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5380.2.2
    · exact block5381.2.2
    · exact block5382.2.2
    · exact block5383.2.2
    · exact block5384.2.2


theorem block5378 : Check 13 4 (many cos48 48 21 3 start)
    7818245269602187656 7833982368150661444 7850067039121800884 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 21 3 start)
      (fun i => ([5551836218543610744, 201956595963503821, 19530433890215833, 5286966820846994, 802683232391409] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5379.1
    · exact block5385.1
    · exact block5386.1
    · exact block5387.1
    · exact block5388.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 21 3 start)
      (fun i => ([5574759341691536636, 202158715516738617, 19297352853733858, 5197135327776416, 781781459172373] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5379.2.1
    · exact block5385.2.1
    · exact block5386.2.1
    · exact block5387.2.1
    · exact block5388.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 21 3 start)
      (fun i => ([5597828635670822980, 202367958566386727, 19067674869895051, 5108992331039048, 761423965572083] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5379.2.2
    · exact block5385.2.2
    · exact block5386.2.2
    · exact block5387.2.2
    · exact block5388.2.2


theorem block5377 : Check 14 4 (many cos48 48 21 3 start)
    14082425163040081712 14007952473402920636 13935636363509731388 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 21 3 start)
      (fun i => ([7818245269602187656, 451397031834570704, 91311757110767279, 13814904770757714, 1215282214916680] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5378.1
    · exact block5389.1
    · exact block5390.1
    · exact block5391.1
    · exact block5392.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 21 3 start)
      (fun i => ([7833982368150661444, 446337370703484108, 89699867797758859, 13489091491423694, 1176461547038469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5378.2.1
    · exact block5389.2.1
    · exact block5390.2.1
    · exact block5391.2.1
    · exact block5392.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 21 3 start)
      (fun i => ([7850067039121800884, 441369786230155816, 88120906341479301, 13171474595093400, 1138880956761997] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5378.2.2
    · exact block5389.2.2
    · exact block5390.2.2
    · exact block5391.2.2
    · exact block5392.2.2


theorem block5376 : Check 15 4 (many cos48 48 21 3 start)
    32098528110649412872 31686117853268601708 31283309618077378148 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 21 3 start)
      (fun i => ([14082425163040081712, 1502997267281200909, 222585404740138778, 19874465537629077, 880762399516422] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5377.1
    · exact block5393.1
    · exact block5394.1
    · exact block5395.1
    · exact block5396.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 21 3 start)
      (fun i => ([14007952473402920636, 1476800340884904875, 217927946148941697, 19368246834751368, 856752906237348] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5377.2.1
    · exact block5393.2.1
    · exact block5394.2.1
    · exact block5395.2.1
    · exact block5396.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 21 3 start)
      (fun i => ([13935636363509731388, 1451153436616857780, 213379198167197507, 18875332470976894, 833397909298984] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5377.2.2
    · exact block5393.2.2
    · exact block5394.2.2
    · exact block5395.2.2
    · exact block5396.2.2


theorem block5375 : Check 16 4 (many cos48 48 21 3 start)
    68869024028213922032 67734165733539618100 66624811413468232492 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 21 3 start)
      (fun i => ([32098528110649412872, 3543311835588928722, 330737144883286691, 15172134059092202, 50091610203021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5376.1
    · exact block5397.1
    · exact block5398.1
    · exact block5399.1
    · exact block5400.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 21 3 start)
      (fun i => ([31686117853268601708, 3474868610166679724, 323873246015766821, 14854527939571957, 49762530804517] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5376.2.1
    · exact block5397.2.1
    · exact block5398.2.1
    · exact block5399.2.1
    · exact block5400.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 21 3 start)
      (fun i => ([31283309618077378148, 3407927948588266786, 317162078609577901, 14543667195059089, 49435613309974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5376.2.2
    · exact block5397.2.2
    · exact block5398.2.2
    · exact block5399.2.2
    · exact block5400.2.2


theorem block5374 : Check 17 4 (many cos48 48 21 3 start)
    122686430910687550328 120558094127725739876 118475536933665433076 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 21 3 start)
      (fun i => ([68869024028213922032, 5776951645989177351, 308022065299614554, 5836949757423504, 1405109695744254] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5375.1
    · exact block5401.1
    · exact block5402.1
    · exact block5403.1
    · exact block5404.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 21 3 start)
      (fun i => ([67734165733539618100, 5668858805332518247, 302654533854600117, 5814647400441144, 1455026387591024] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5375.2.1
    · exact block5401.2.1
    · exact block5402.2.1
    · exact block5403.2.1
    · exact block5404.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 21 3 start)
      (fun i => ([66624811413468232492, 5562995035016020583, 297385857449938494, 5793662476727721, 1506716375951562] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5375.2.2
    · exact block5401.2.2
    · exact block5402.2.2
    · exact block5403.2.2
    · exact block5404.2.2


theorem block5373 : Check 18 4 (many cos48 48 21 3 start)
    185681317705297846696 182777370365434636812 179948878750174250628 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 21 3 start)
      (fun i => ([122686430910687550328, 6960085037944789078, 249118966420748242, 36039915715120164, 11379624629386293] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5374.1
    · exact block5405.1
    · exact block5406.1
    · exact block5407.1
    · exact block5408.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 21 3 start)
      (fun i => ([120558094127725739876, 6848512424768888385, 250088811774557190, 38373800210647701, 12567734389230679] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5374.2.1
    · exact block5405.2.1
    · exact block5406.2.1
    · exact block5407.2.1
    · exact block5408.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 21 3 start)
      (fun i => ([118475536933665433076, 6739147692541107001, 251254636384323311, 40874085921406141, 13879890841950348] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5374.2.2
    · exact block5405.2.2
    · exact block5406.2.2
    · exact block5407.2.2
    · exact block5408.2.2


theorem block5372 : Check 19 4 (many cos48 48 21 3 start)
    278582488196115560176 278444544484508038060 278779712614129142924 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 21 3 start)
      (fun i => ([185681317705297846696, 8308598961001307793, 800471012808971634, 205566798136827082, 40183559688341581] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5373.1
    · exact block5409.1
    · exact block5410.1
    · exact block5411.1
    · exact block5412.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 21 3 start)
      (fun i => ([182777370365434636812, 8344142293663806036, 864083755198412234, 231291616207001898, 48418370398562413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5373.2.1
    · exact block5409.2.1
    · exact block5410.2.1
    · exact block5411.2.1
    · exact block5412.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 21 3 start)
      (fun i => ([179948878750174250628, 8391207501728588720, 934404013579735449, 260688302830723436, 58340739601836363] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5373.2.2
    · exact block5409.2.2
    · exact block5410.2.2
    · exact block5411.2.2
    · exact block5412.2.2


theorem block5371 : Check 20 4 (many cos48 48 21 3 start)
    533647623961772266256 561329738825055239788 594381181247703628900 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 21 3 start)
      (fun i => ([278582488196115560176, 18747244946655770869, 3430540004156533147, 661499004243505208, 99140497303848559] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5372.1
    · exact block5413.1
    · exact block5414.1
    · exact block5415.1
    · exact block5416.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 21 3 start)
      (fun i => ([278444544484508038060, 20145344136446223123, 3917300701706444577, 799457747405610856, 132786030690199969] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5372.2.1
    · exact block5413.2.1
    · exact block5414.2.1
    · exact block5415.2.1
    · exact block5416.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 21 3 start)
      (fun i => ([278779712614129142924, 21742345555941091330, 4490100407146939467, 970459238273944751, 177849924359561006] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5372.2.2
    · exact block5413.2.2
    · exact block5414.2.2
    · exact block5415.2.2
    · exact block5416.2.2


theorem block5417 : Check 20 3 (many cos48 48 21 4 start)
    60142820438778502988 69002093570375825288 79705863423991674670 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 4 start)
      (fun i => ([22636424872710422982, 4461605802712837121, 816202398274984836, 117791496311404906] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5418.1
    · exact block5419.1
    · exact block5420.1
    · exact block5421.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 4 start)
      (fun i => ([24769827336937454186, 5150046416657191675, 1003040927804807643, 161937074979691167] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5418.2.1
    · exact block5419.2.1
    · exact block5420.2.1
    · exact block5421.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 4 start)
      (fun i => ([27225259882169238334, 5971704961385439458, 1239112871577530001, 222627414322429947] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5418.2.2
    · exact block5419.2.2
    · exact block5420.2.2
    · exact block5421.2.2


theorem block4 : Check 21 7 start
    330237474020177960859801582 551935702438550621923710598 1577404914481893792204293090 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 7 start
      (fun i => ([316320296889627699599376612, 906658320295215638713693, 12300262934333228053713, 533647623961772266256, 60142820438778502988, 10299390073430604527, 1542984384603689787, 193739410868331482] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5.1
    · exact block4030.1
    · exact block5118.1
    · exact block5371.1
    · exact block5417.1
    · exact block5422.1
    · exact block5423.1
    · exact block5424.1
  · refine merge cos48 48 (charge 2240 4 2) 20 7 start
      (fun i => ([537479520821828076737287408, 944425664778972354516449, 12250796655593432946658, 561329738825055239788, 69002093570375825288, 12494719125346500114, 2027189598105943609, 291088159950121549] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5.2.1
    · exact block4030.2.1
    · exact block5118.2.1
    · exact block5371.2.1
    · exact block5417.2.1
    · exact block5422.2.1
    · exact block5423.2.1
    · exact block5424.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 7 start
      (fun i => ([1562291335988126152637810358, 990325212781978811175818, 12219481462427118148384, 594381181247703628900, 79705863423991674670, 15279338791036080013, 2686073631660536078, 437351989888794673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5.2.2
    · exact block4030.2.2
    · exact block5118.2.2
    · exact block5371.2.2
    · exact block5417.2.2
    · exact block5422.2.2
    · exact block5423.2.2
    · exact block5424.2.2


theorem block5438 : Check 8 6 (many cos48 48 22 1 start)
    207649866436182288321572 241479365508870648804429 282046912703443390245482 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 7 6 (many cos48 48 22 1 start)
      (fun i => ([169295521291117997334636, 2989400785490960225942, 36230404209525884824, 1574391301041515881, 216861423512216329, 19203378525125197, 1172939294010757] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5439.1
    · exact block5440.1
    · exact block5441.1
    · exact block5442.1
    · exact block5443.1
    · exact block5444.1
    · exact block5445.1
  · refine merge cos48 48 (charge 2240 4 2) 7 6 (many cos48 48 22 1 start)
      (fun i => ([199542270700343776244649, 3282365257420446434933, 37482018788716646490, 1535372611010023673, 210384463326457753, 18572872746038009, 1136119239431329] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5439.2.1
    · exact block5440.2.1
    · exact block5441.2.1
    · exact block5442.2.1
    · exact block5443.2.1
    · exact block5444.2.1
    · exact block5445.2.1
  · refine merge cos48 48 (charge 2240 4 3) 7 6 (many cos48 48 22 1 start)
      (fun i => ([236116944575300089663038, 3609078608214836063077, 38815447185929581396, 1497458586292488871, 204105339905792094, 17963093252414045, 1100455013142550] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5439.2.2
    · exact block5440.2.2
    · exact block5441.2.2
    · exact block5442.2.2
    · exact block5443.2.2
    · exact block5444.2.2
    · exact block5445.2.2


theorem block5437 : Check 9 6 (many cos48 48 22 1 start)
    239561805081362739563760 275406966584342920365669 318202831936662587848078 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 6 (many cos48 48 22 1 start)
      (fun i => ([207649866436182288321572, 2388801055873926172829, 43158727830151882932, 3714413805475584232, 252205998469113992, 10183933342803062, 177205839455769] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5438.1
    · exact block5446.1
    · exact block5447.1
    · exact block5448.1
    · exact block5449.1
    · exact block5450.1
    · exact block5451.1
  · refine merge cos48 48 (charge 2240 4 2) 8 6 (many cos48 48 22 1 start)
      (fun i => ([241479365508870648804429, 2561281968477285361910, 42555498499436005956, 3613071165467808956, 245311283501408686, 9949207406626758, 175022522296966] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5438.2.1
    · exact block5446.2.1
    · exact block5447.2.1
    · exact block5448.2.1
    · exact block5449.2.1
    · exact block5450.2.1
    · exact block5451.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 6 (many cos48 48 22 1 start)
      (fun i => ([282046912703443390245482, 2751265763364556849398, 41987635388316994957, 3514557817516327593, 238605852575206221, 9719951531727578, 172866105345461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5438.2.2
    · exact block5446.2.2
    · exact block5447.2.2
    · exact block5448.2.2
    · exact block5449.2.2
    · exact block5450.2.2
    · exact block5451.2.2


theorem block5452 : Check 9 5 (many cos48 48 10 1 (many cos48 48 22 1 start))
    2278104809742465308539 2362879034843211631942 2456983121026248629655 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 10 1 (many cos48 48 22 1 start))
      (fun i => ([1702962994711678900731, 41404970673160342164, 3579195812814660823, 216522314207921453, 7499023365930055, 80274396513519] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5453.1
    · exact block5454.1
    · exact block5455.1
    · exact block5456.1
    · exact block5457.1
    · exact block5458.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 10 1 (many cos48 48 22 1 start))
      (fun i => ([1799981495185686820270, 40600672866864523480, 3485474376014466809, 211017906165074693, 7348200239685181, 79607372503581] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5453.2.1
    · exact block5454.2.1
    · exact block5455.2.1
    · exact block5456.2.1
    · exact block5457.2.1
    · exact block5458.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 10 1 (many cos48 48 22 1 start))
      (fun i => ([1905933723067731397443, 39824840753475237398, 3394252365511713967, 205654158094221502, 7200461090583852, 78945890995976] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5453.2.2
    · exact block5454.2.2
    · exact block5455.2.2
    · exact block5456.2.2
    · exact block5457.2.2
    · exact block5458.2.2


theorem block5436 : Check 10 6 (many cos48 48 22 1 start)
    271863496832379940029540 308611733093169809729625 352425633838060952418834 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 6 (many cos48 48 22 1 start)
      (fun i => ([239561805081362739563760, 2278104809742465308539, 71792882619008721668, 3930739092809777317, 115599035620964830, 988190148141520, 145641563349398] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5437.1
    · exact block5452.1
    · exact block5459.1
    · exact block5460.1
    · exact block5461.1
    · exact block5462.1
    · exact block5463.1
  · refine merge cos48 48 (charge 2240 4 2) 9 6 (many cos48 48 22 1 start)
      (fun i => ([275406966584342920365669, 2362879034843211631942, 70137565177485301937, 3840809667226850472, 113485672332191089, 982528800636935, 147287710741188] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5437.2.1
    · exact block5452.2.1
    · exact block5459.2.1
    · exact block5460.2.1
    · exact block5461.2.1
    · exact block5462.2.1
    · exact block5463.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 6 (many cos48 48 22 1 start)
      (fun i => ([318202831936662587848078, 2456983121026248629655, 68526556748928372412, 3752969031608436655, 111412062614089932, 976932839818815, 148952464093894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5437.2.2
    · exact block5452.2.2
    · exact block5459.2.2
    · exact block5460.2.2
    · exact block5461.2.2
    · exact block5462.2.2
    · exact block5463.2.2


theorem block5465 : Check 9 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
    1793337547690982183352 1836363618365843606444 1884427744764629478753 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
      (fun i => ([1258503374038740779284, 39105021463194740334, 3235118919429945279, 174690651206149206, 5041104090465394, 20681855219424] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5466.1
    · exact block5467.1
    · exact block5468.1
    · exact block5469.1
    · exact block5470.1
    · exact block5471.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
      (fun i => ([1313296543247315837710, 38278834596235618271, 3155699643015331203, 170670290493785610, 4955764670931327, 20594449405717] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5466.2.1
    · exact block5467.2.1
    · exact block5468.2.1
    · exact block5469.2.1
    · exact block5470.2.1
    · exact block5471.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
      (fun i => ([1372805875712980499305, 37476163457473787572, 3078259318783931994, 166743165162766925, 4871903441461025, 20507412987124] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5466.2.2
    · exact block5467.2.2
    · exact block5468.2.2
    · exact block5469.2.2
    · exact block5470.2.2
    · exact block5471.2.2


theorem block5464 : Check 10 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
    2580166927839873640680 2605887299990694148700 2637056258067762460253 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
      (fun i => ([1793337547690982183352, 65121745385061186620, 3230561613957353917, 79051390676231702, 717671585618497, 248023719919329] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5465.1
    · exact block5472.1
    · exact block5473.1
    · exact block5474.1
    · exact block5475.1
    · exact block5476.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
      (fun i => ([1836363618365843606444, 63671328778660317212, 3162999558877696157, 77808720679369688, 720747537684695, 251688305474163] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5465.2.1
    · exact block5472.2.1
    · exact block5473.2.1
    · exact block5474.2.1
    · exact block5475.2.1
    · exact block5476.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 11 1 (many cos48 48 22 1 start))
      (fun i => ([1884427744764629478753, 62256054827691401186, 3096874108617444821, 76586470882923531, 723874821771549, 255407035799075] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5465.2.2
    · exact block5472.2.2
    · exact block5473.2.2
    · exact block5474.2.2
    · exact block5475.2.2
    · exact block5476.2.2


theorem block5435 : Check 11 6 (many cos48 48 22 1 start)
    307961060281651407238572 344915229646684638281593 389002629152584325668710 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 6 (many cos48 48 22 1 start)
      (fun i => ([271863496832379940029540, 2580166927839873640680, 79646918991613401230, 2167865375585464476, 36154628744390518, 6011289157470689, 866206025266161] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5436.1
    · exact block5464.1
    · exact block5477.1
    · exact block5478.1
    · exact block5479.1
    · exact block5480.1
    · exact block5481.1
  · refine merge cos48 48 (charge 2240 4 2) 10 6 (many cos48 48 22 1 start)
      (fun i => ([308611733093169809729625, 2605887299990694148700, 78025091177012825580, 2133646287778228496, 36359494631385608, 6129273733386952, 890276451091136] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5436.2.1
    · exact block5464.2.1
    · exact block5477.2.1
    · exact block5478.2.1
    · exact block5479.2.1
    · exact block5480.2.1
    · exact block5481.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 6 (many cos48 48 22 1 start)
      (fun i => ([352425633838060952418834, 2637056258067762460253, 76438001395424781470, 2100028121413980086, 36571321822284901, 6249772462983097, 915015754045219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5436.2.2
    · exact block5464.2.2
    · exact block5477.2.2
    · exact block5478.2.2
    · exact block5479.2.2
    · exact block5480.2.2
    · exact block5481.2.2


theorem block5484 : Check 9 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
    1443040870248022433586 1464498109252514821863 1488823394078667483442 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([965145632571130204042, 35629593392764145452, 2767271783610137712, 133278774272175002, 3076572837186019, 144878012027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5485.1
    · exact block5486.1
    · exact block5487.1
    · exact block5488.1
    · exact block5489.1
    · exact block5490.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([996760492346196099051, 34885343934938883430, 2704903632859397498, 130566143589852935, 3034201511392660, 144826698156] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5485.2.1
    · exact block5486.2.1
    · exact block5487.2.1
    · exact block5488.2.1
    · exact block5489.2.1
    · exact block5490.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([1030996620949929505404, 34159625330211578939, 2643959311514848841, 127909353924082531, 2992430241109423, 144775402459] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5485.2.2
    · exact block5486.2.2
    · exact block5487.2.2
    · exact block5488.2.2
    · exact block5489.2.2
    · exact block5490.2.2


theorem block5483 : Check 10 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
    2110417051563740854968 2118261598642798204163 2129267626578839793562 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([1443040870248022433586, 56283076017631401235, 2510323505161996881, 50540601122591485, 973159126192253, 355628531932336] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5484.1
    · exact block5491.1
    · exact block5492.1
    · exact block5493.1
    · exact block5494.1
    · exact block5495.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([1464498109252514821863, 55114755982071385470, 2463352622570799122, 49893852553028856, 984183972761630, 361929521072620] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5484.2.1
    · exact block5491.2.1
    · exact block5492.2.1
    · exact block5493.2.1
    · exact block5494.2.1
    · exact block5495.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([1488823394078667483442, 53972118818243237844, 2417278092354042822, 49256322092790947, 995348841744952, 368342150479590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5484.2.2
    · exact block5491.2.2
    · exact block5492.2.2
    · exact block5493.2.2
    · exact block5494.2.2
    · exact block5495.2.2


theorem block5482 : Check 11 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
    2826396640701709939324 2821438621473791025559 2819891497028528866822 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([2110417051563740854968, 64962366069876865046, 1563131641503273387, 39769139363739476, 7738239107593605, 939765667589123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5483.1
    · exact block5496.1
    · exact block5497.1
    · exact block5498.1
    · exact block5499.1
    · exact block5500.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([2118261598642798204163, 63756620036629924662, 1543137317563393311, 40279261372547723, 7900567872239499, 966981955464518] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5483.2.1
    · exact block5496.2.1
    · exact block5497.2.1
    · exact block5498.2.1
    · exact block5499.2.1
    · exact block5500.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 12 1 (many cos48 48 22 1 start))
      (fun i => ([2129267626578839793562, 62574354221436139186, 1523479495272708009, 40799812570989252, 8066548155628593, 994986446560420] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5483.2.2
    · exact block5496.2.2
    · exact block5497.2.2
    · exact block5498.2.2
    · exact block5499.2.2
    · exact block5500.2.2


theorem block5434 : Check 12 6 (many cos48 48 22 1 start)
    345868098191762001691112 382710148732464673981129 426727476857065388708126 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 6 (many cos48 48 22 1 start)
      (fun i => ([307961060281651407238572, 2826396640701709939324, 62158920434609500205, 1397598987441608754, 142193349873218730, 15328262544007062, 901988200404947] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5435.1
    · exact block5482.1
    · exact block5501.1
    · exact block5502.1
    · exact block5503.1
    · exact block5504.1
    · exact block5505.1
  · refine merge cos48 48 (charge 2240 4 2) 11 6 (many cos48 48 22 1 start)
      (fun i => ([344915229646684638281593, 2821438621473791025559, 61246941862004146065, 1405730839754102316, 145188178420300976, 15716950768049219, 927572582821470] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5435.2.1
    · exact block5482.2.1
    · exact block5501.2.1
    · exact block5502.2.1
    · exact block5503.2.1
    · exact block5504.2.1
    · exact block5505.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 6 (many cos48 48 22 1 start)
      (fun i => ([389002629152584325668710, 2819891497028528866822, 60352290620914085280, 1414229195492589151, 148251509944712183, 16115732961550495, 953882651697463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5435.2.2
    · exact block5482.2.2
    · exact block5501.2.2
    · exact block5502.2.2
    · exact block5503.2.2
    · exact block5504.2.2
    · exact block5505.2.2


theorem block5509 : Check 9 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
    1174648725346672688248 1185520345836898461451 1198117615695920350408 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([763486829256322147792, 31257574100571661904, 2266952787065825577, 97139758104958803, 1706471989273019, 10787326948518] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5510.1
    · exact block5511.1
    · exact block5512.1
    · exact block5513.1
    · exact block5514.1
    · exact block5515.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([782508839289402946273, 30640952792010075869, 2220820431992825931, 95422216382275905, 1687972314072700, 10820374182214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5510.2.1
    · exact block5511.2.1
    · exact block5512.2.1
    · exact block5513.2.1
    · exact block5514.2.1
    · exact block5515.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([803078658946135761050, 30038066263453398583, 2175638252277797553, 93735529910703809, 1669678981967199, 10853522656899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5510.2.2
    · exact block5511.2.2
    · exact block5512.2.2
    · exact block5513.2.2
    · exact block5514.2.2
    · exact block5515.2.2


theorem block5508 : Check 10 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
    1719007655126769534126 1719791660511644019023 1722497533035451844410 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([1174648725346672688248, 46698906905515611511, 1867655125440959868, 31540376773953095, 1575403119429868, 449791119740594] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5509.1
    · exact block5516.1
    · exact block5517.1
    · exact block5518.1
    · exact block5519.1
    · exact block5520.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([1185520345836898461451, 45815146588791880518, 1836930190794405347, 31253026570058923, 1596482486729282, 458763453358816] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5509.2.1
    · exact block5516.2.1
    · exact block5517.2.1
    · exact block5518.2.1
    · exact block5519.2.1
    · exact block5520.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([1198117615695920350408, 44948899458367230749, 1806723817945326790, 30969592194067587, 1617867375468653, 467914765100491] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5509.2.2
    · exact block5516.2.2
    · exact block5517.2.2
    · exact block5518.2.2
    · exact block5519.2.2
    · exact block5520.2.2


theorem block5507 : Check 11 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
    2278317113786093692932 2270334186719201829153 2264430746841107030654 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([1719007655126769534126, 50982959208419541815, 1120233560474421338, 48885268634351230, 9112264002507002, 960048287600893] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5508.1
    · exact block5521.1
    · exact block5522.1
    · exact block5523.1
    · exact block5524.1
    · exact block5525.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([1719791660511644019023, 50138254576531606801, 1110237775248949081, 49673926928581139, 9311679088047929, 988154717295420] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5508.2.1
    · exact block5521.2.1
    · exact block5522.2.1
    · exact block5523.2.1
    · exact block5524.2.1
    · exact block5525.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([1722497533035451844410, 49308390063096346022, 1100431999874726739, 50477867237943858, 9515713911352977, 1017083992465927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5508.2.2
    · exact block5521.2.2
    · exact block5522.2.2
    · exact block5523.2.2
    · exact block5524.2.2
    · exact block5525.2.2


theorem block5506 : Check 12 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
    2828603041009323663712 2815934947672970040107 2805480042075491313236 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([2278317113786093692932, 48115863078132047286, 1371328615482363322, 162744100774014155, 15366462762532166, 790835615351855] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5507.1
    · exact block5526.1
    · exact block5527.1
    · exact block5528.1
    · exact block5529.1
    · exact block5530.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([2270334186719201829153, 47553648443601894321, 1387090191077842444, 166182087517035815, 15751545024595441, 811820978283422] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5507.2.1
    · exact block5526.2.1
    · exact block5527.2.1
    · exact block5528.2.1
    · exact block5529.2.1
    · exact block5530.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 13 1 (many cos48 48 22 1 start))
      (fun i => ([2264430746841107030654, 47002443007729508823, 1403265430107257480, 169698313804311938, 16146440324815685, 833363202146416] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5507.2.2
    · exact block5526.2.2
    · exact block5527.2.2
    · exact block5528.2.2
    · exact block5529.2.2
    · exact block5530.2.2


theorem block5531 : Check 12 4 (many cos48 48 13 2 (many cos48 48 22 1 start))
    53895440566615675520 53875393467045632249 53868896741433369436 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 2 (many cos48 48 22 1 start))
      (fun i => ([37388851497140143128, 1460945590525013627, 180418371945800352, 14948034951292383, 665393758428667] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5532.1
    · exact block5533.1
    · exact block5534.1
    · exact block5535.1
    · exact block5536.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 2 (many cos48 48 22 1 start))
      (fun i => ([37088181814321806513, 1483134430637132365, 184216248086991354, 15313784358868198, 681572128449499] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5532.2.1
    · exact block5533.2.1
    · exact block5534.2.1
    · exact block5535.2.1
    · exact block5536.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 2 (many cos48 48 22 1 start))
      (fun i => ([36794801404106667628, 1505812865702866706, 188099477464484446, 15688582837867941, 698143859022959] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5532.2.2
    · exact block5533.2.2
    · exact block5534.2.2
    · exact block5535.2.2
    · exact block5536.2.2


theorem block5433 : Check 13 6 (many cos48 48 22 1 start)
    383582932110697183326440 420282060555627116345577 464184059233461156686286 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 6 (many cos48 48 22 1 start)
      (fun i => ([345868098191762001691112, 2828603041009323663712, 53895440566615675520, 2965628906254166150, 254529470830123320, 11838166119999430, 161983303454191] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5434.1
    · exact block5506.1
    · exact block5531.1
    · exact block5537.1
    · exact block5538.1
    · exact block5539.1
    · exact block5540.1
  · refine merge cos48 48 (charge 2240 4 2) 12 6 (many cos48 48 22 1 start)
      (fun i => ([382710148732464673981129, 2815934947672970040107, 53875393467045632249, 3021730295858067772, 259839610830599712, 12083325960271889, 163914735265174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5434.2.1
    · exact block5506.2.1
    · exact block5531.2.1
    · exact block5537.2.1
    · exact block5538.2.1
    · exact block5539.2.1
    · exact block5540.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 6 (many cos48 48 22 1 start)
      (fun i => ([426727476857065388708126, 2805480042075491313236, 53868896741433369436, 3079036680040533973, 265264717836083391, 12333595250677898, 165869196788238] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5434.2.2
    · exact block5506.2.2
    · exact block5531.2.2
    · exact block5537.2.2
    · exact block5538.2.2
    · exact block5539.2.2
    · exact block5540.2.2


theorem block5545 : Check 9 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
    962657159989630954453 968591179700590822739 975619997555646865307 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([618680766677167632901, 26622841738799477360, 1804602255597269318, 68650930743534760, 881898422236274, 39355228627891] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5546.1
    · exact block5547.1
    · exact block5548.1
    · exact block5549.1
    · exact block5550.1
    · exact block5551.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([630855131109258807617, 26138446357285511205, 1771793350695438800, 67607506715482866, 874796333509514, 39585835623771] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5546.2.1
    · exact block5547.2.1
    · exact block5548.2.1
    · exact block5549.2.1
    · exact block5550.2.1
    · exact block5551.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([644001821426028017037, 25663752831998567567, 1739588281770681209, 66580274949301477, 867754668216240, 39817793890840] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5546.2.2
    · exact block5547.2.2
    · exact block5548.2.2
    · exact block5549.2.2
    · exact block5550.2.2
    · exact block5551.2.2


theorem block5544 : Check 10 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
    1395463075027458973343 1394201164287179182249 1394159773639362926117 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([962657159989630954453, 37676661720817641673, 1354107799197864208, 20942598568772929, 2288320286381118, 516011041397190] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5545.1
    · exact block5552.1
    · exact block5553.1
    · exact block5554.1
    · exact block5555.1
    · exact block5556.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([968591179700590822739, 37034769077202394035, 1334779882535721463, 20856906412400394, 2321007498602922, 527043757977980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5545.2.1
    · exact block5552.2.1
    · exact block5553.2.1
    · exact block5554.2.1
    · exact block5555.2.1
    · exact block5556.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([975619997555646865307, 36404281286889559613, 1315738657129614373, 20773179881242653, 2354206794164927, 538312362602605] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5545.2.2
    · exact block5552.2.2
    · exact block5553.2.2
    · exact block5554.2.2
    · exact block5555.2.2
    · exact block5556.2.2


theorem block5543 : Check 11 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
    1825812061914778325831 1818817622496374936093 1813140919283011686463 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([1395463075027458973343, 39136122226271858376, 835381903913790177, 59370476379798255, 9914936458438598, 926732530944169] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5544.1
    · exact block5557.1
    · exact block5558.1
    · exact block5559.1
    · exact block5560.1
    · exact block5561.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([1394201164287179182249, 38567037107985933498, 831838542438014302, 60390113873618419, 10135351237733189, 953381965866192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5544.2.1
    · exact block5557.2.1
    · exact block5558.2.1
    · exact block5559.2.1
    · exact block5560.2.1
    · exact block5561.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([1394159773639362926117, 38006979064596580929, 828418510191000492, 61429466830876474, 10360896448269823, 980797740975863] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5544.2.2
    · exact block5557.2.2
    · exact block5558.2.2
    · exact block5559.2.2
    · exact block5560.2.2
    · exact block5561.2.2


theorem block5542 : Check 12 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
    2270855690368254092689 2261891801744266717153 2254342913064859918709 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([1825812061914778325831, 37359048338754947045, 1409623588239999147, 173588865643998318, 14504294579647564, 648397451083124] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5543.1
    · exact block5562.1
    · exact block5563.1
    · exact block5564.1
    · exact block5565.1
    · exact block5566.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([1818817622496374936093, 37047616263900194942, 1430332991226975759, 177189117083818262, 14854011904948598, 663957522170390] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5543.2.1
    · exact block5562.2.1
    · exact block5563.2.1
    · exact block5564.2.1
    · exact block5565.2.1
    · exact block5566.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([1813140919283011686463, 36743381656053386027, 1451497723504535939, 180869138934325613, 15212258179939530, 679890999741343] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5543.2.2
    · exact block5562.2.2
    · exact block5563.2.2
    · exact block5564.2.2
    · exact block5565.2.2
    · exact block5566.2.2


theorem block5567 : Check 12 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 22 1 start)))
    47040412583990317982 47231938594965761235 47435190071744299991 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 22 1 start)))
      (fun i => ([29595680972082873790, 1565038334880580895, 186599287868778701, 13679667832793612, 518290835169539] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5568.1
    · exact block5569.1
    · exact block5570.1
    · exact block5571.1
    · exact block5572.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 22 1 start)))
      (fun i => ([29476167800000696139, 1591133295321170760, 190429713945932829, 13997529549262944, 529397007306057] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5568.2.1
    · exact block5569.2.1
    · exact block5570.2.1
    · exact block5571.2.1
    · exact block5572.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 22 1 start)))
      (fun i => ([29361872449924085839, 1617761959669429984, 194343313552902757, 14322830016067721, 540741167558815] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5568.2.2
    · exact block5569.2.2
    · exact block5570.2.2
    · exact block5571.2.2
    · exact block5572.2.2


theorem block5541 : Check 13 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
    2884646806904939897229 2880299259118517630727 2877539143635164432715 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([2270855690368254092689, 47040412583990317982, 3083848018706464582, 240856710966279023, 9528051270592417, 71530299197695] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5542.1
    · exact block5567.1
    · exact block5573.1
    · exact block5574.1
    · exact block5575.1
    · exact block5576.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([2261891801744266717153, 47231938594965761235, 3141475176060329921, 245627940659446156, 9706525739270338, 72095946337027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5542.2.1
    · exact block5567.2.1
    · exact block5573.2.1
    · exact block5574.2.1
    · exact block5575.2.1
    · exact block5576.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 14 1 (many cos48 48 22 1 start))
      (fun i => ([2254342913064859918709, 47435190071744299991, 3200280168730928632, 250496598100997934, 9888374267706861, 72666066499538] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5542.2.2
    · exact block5567.2.2
    · exact block5573.2.2
    · exact block5574.2.2
    · exact block5575.2.2
    · exact block5576.2.2


theorem block5578 : Check 12 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
    42687188860381765632 43024966222385092327 43373502635942648145 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
      (fun i => ([24272176862286739368, 1690972934923557729, 187245659725880976, 12103126446588208, 377039937162397] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5579.1
    · exact block5580.1
    · exact block5581.1
    · exact block5582.1
    · exact block5583.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
      (fun i => ([24280801049036179615, 1719897235452189542, 190963430082189657, 12366320118991279, 383920246945230] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5579.2.1
    · exact block5580.2.1
    · exact block5581.2.1
    · exact block5582.2.1
    · exact block5583.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
      (fun i => ([24293634962300601569, 1749384913779221252, 194758546663541006, 12635263303766761, 390926110172254] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5579.2.2
    · exact block5580.2.2
    · exact block5581.2.2
    · exact block5582.2.2
    · exact block5583.2.2


theorem block5577 : Check 13 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
    73470877857105795120 74368254802463382919 75287216488956352465 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
      (fun i => ([42687188860381765632, 3156084781231951357, 220937286769299789, 7258178227101120, 15885071124241] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5578.1
    · exact block5584.1
    · exact block5585.1
    · exact block5586.1
    · exact block5587.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
      (fun i => ([43024966222385092327, 3213205177698281356, 225052749753180722, 7378939315869125, 15944144243151] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5578.2.1
    · exact block5584.2.1
    · exact block5585.2.1
    · exact block5586.2.1
    · exact block5587.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 2 (many cos48 48 22 1 start))
      (fun i => ([43373502635942648145, 3271434908239094326, 229246789977577398, 7501736645200569, 16003437042122] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5578.2.2
    · exact block5584.2.2
    · exact block5585.2.2
    · exact block5586.2.2
    · exact block5587.2.2


theorem block5432 : Check 14 6 (many cos48 48 22 1 start)
    423354604481225784993204 460068236259056516597441 504005313774384138903086 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 6 (many cos48 48 22 1 start)
      (fun i => ([383582932110697183326440, 2884646806904939897229, 73470877857105795120, 4398938113830321685, 180765792757479387, 2236204521097508, 230882816842950] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5433.1
    · exact block5541.1
    · exact block5577.1
    · exact block5588.1
    · exact block5589.1
    · exact block5590.1
    · exact block5591.1
  · refine merge cos48 48 (charge 2240 4 2) 13 6 (many cos48 48 22 1 start)
      (fun i => ([420282060555627116345577, 2880299259118517630727, 74368254802463382919, 4474875991499047821, 183591585059138024, 2253114238460578, 227638618132811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5433.2.1
    · exact block5541.2.1
    · exact block5577.2.1
    · exact block5588.2.1
    · exact block5589.2.1
    · exact block5590.2.1
    · exact block5591.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 6 (many cos48 48 22 1 start)
      (fun i => ([464184059233461156686286, 2877539143635164432715, 75287216488956352465, 4552191021862463820, 186462561708178518, 2270236955098341, 224440004561552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5433.2.2
    · exact block5541.2.2
    · exact block5577.2.2
    · exact block5588.2.2
    · exact block5589.2.2
    · exact block5590.2.2
    · exact block5591.2.2


theorem block5597 : Check 9 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
    795223080038764162664 798934129574724170521 803375881911298717209 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([511528384376262575928, 22305446201343526948, 1419062506667394981, 47977183453318340, 465480344176472, 72508705341658] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5598.1
    · exact block5599.1
    · exact block5600.1
    · exact block5601.1
    · exact block5602.1
    · exact block5603.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([519912189934655036327, 21935066154638008057, 1396093295559678927, 47351815861508333, 463278124513299, 73086013130187] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5598.2.1
    · exact block5599.2.1
    · exact block5600.2.1
    · exact block5601.2.1
    · exact block5602.2.1
    · exact block5603.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([528944061353885759729, 21571375993412096660, 1373500769321225202, 46734813714845671, 461092248735058, 73667917391390] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5598.2.2
    · exact block5599.2.2
    · exact block5600.2.2
    · exact block5601.2.2
    · exact block5602.2.2
    · exact block5603.2.2


theorem block5596 : Check 10 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
    1136176205988774127390 1134828740026779141681 1134291446187872799003 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([795223080038764162664, 30028853707518895779, 977894432273227309, 16233251989417965, 2907714407906134, 547946003312083] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5597.1
    · exact block5604.1
    · exact block5605.1
    · exact block5606.1
    · exact block5607.1
    · exact block5608.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([798934129574724170521, 29570373707061394136, 965902425382418015, 16259841605923682, 2950853974646455, 560022490584320] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5597.2.1
    · exact block5604.2.1
    · exact block5605.2.1
    · exact block5606.2.1
    · exact block5607.2.1
    · exact block5608.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([803375881911298717209, 29119192725526240885, 954067679519624934, 16287982756013802, 2994694195254306, 572365138288342] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5597.2.2
    · exact block5604.2.2
    · exact block5605.2.2
    · exact block5606.2.2
    · exact block5607.2.2
    · exact block5608.2.2


theorem block5595 : Check 11 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
    1468762091270844486032 1463768221876993174463 1459645383912819910283 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1136176205988774127390, 29952266227282661897, 670320299298997447, 67705868212254669, 10084133431715037, 850340805195791] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5596.1
    · exact block5609.1
    · exact block5610.1
    · exact block5611.1
    · exact block5612.1
    · exact block5613.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1134828740026779141681, 29575046905208383383, 670666943251529591, 68873592490646482, 10306095854343083, 873750014682816] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5596.2.1
    · exact block5609.2.1
    · exact block5610.2.1
    · exact block5611.2.1
    · exact block5612.2.1
    · exact block5613.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1134291446187872799003, 29203300206752103088, 671111662854962854, 70063613292087814, 10533129533783498, 897803661183165] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5596.2.2
    · exact block5609.2.2
    · exact block5610.2.2
    · exact block5611.2.2
    · exact block5612.2.2
    · exact block5613.2.2


theorem block5594 : Check 12 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
    1838361218575870609094 1833108907184386703749 1828802952794195805213 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1468762091270844486032, 29679280528158700963, 1446859317824962035, 173494812055915378, 12955900832909212, 496633729208276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5595.1
    · exact block5614.1
    · exact block5615.1
    · exact block5616.1
    · exact block5617.1
    · exact block5618.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1463768221876993174463, 29531384014634123463, 1469852749041698654, 176957320974080335, 13249049507963656, 507048775650913] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5595.2.1
    · exact block5614.2.1
    · exact block5615.2.1
    · exact block5616.2.1
    · exact block5617.2.1
    · exact block5618.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1459645383912819910283, 29388530374627356085, 1493308626002537770, 180493046080592469, 13548882211326174, 517682238979120] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5595.2.2
    · exact block5614.2.2
    · exact block5615.2.2
    · exact block5616.2.2
    · exact block5617.2.2
    · exact block5618.2.2


theorem block5619 : Check 12 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
    41979199593522584873 42283753684105662504 42598527222693419602 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([24260355209799013713, 1623405159094423938, 181133541377361761, 11826648341621341, 371585686225905] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5620.1
    · exact block5621.1
    · exact block5622.1
    · exact block5623.1
    · exact block5624.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([24253119401988092272, 1650698128887045148, 184683613288982797, 12080920727763643, 378316799824084] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5620.2.1
    · exact block5621.2.1
    · exact block5622.2.1
    · exact block5623.2.1
    · exact block5624.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([24249964471404556442, 1678517281669921383, 188306659624026592, 12340685919963336, 385169844626696] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5620.2.2
    · exact block5621.2.2
    · exact block5622.2.2
    · exact block5623.2.2
    · exact block5624.2.2


theorem block5593 : Check 13 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
    2397546310816013277872 2397837385417959549645 2399224834794881010609 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1838361218575870609094, 41979199593522584873, 3041262060511722232, 214663463374983131, 7112812201835092, 15994946952279] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5594.1
    · exact block5619.1
    · exact block5625.1
    · exact block5626.1
    · exact block5627.1
    · exact block5628.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1833108907184386703749, 42283753684105662504, 3095577853825295489, 218611531952393994, 7229886687643549, 16054634418683] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5594.2.1
    · exact block5619.2.1
    · exact block5625.2.1
    · exact block5626.2.1
    · exact block5627.2.1
    · exact block5628.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([1828802952794195805213, 42598527222693419602, 3150936376702001936, 222634074131173131, 7348913871866505, 16114544617533] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5594.2.2
    · exact block5619.2.2
    · exact block5625.2.2
    · exact block5626.2.2
    · exact block5627.2.2
    · exact block5628.2.2


theorem block5630 : Check 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
    39203926546728630471 39604268396778206780 40014181340327102148 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([20746994967156502887, 1737045853498055962, 176425211115147942, 10075897895532073, 245684510443934] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5631.1
    · exact block5632.1
    · exact block5633.1
    · exact block5634.1
    · exact block5635.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([20829560430860170404, 1766025189773507915, 179737756153551772, 10275360751413108, 249297249969442] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5631.2.1
    · exact block5632.2.1
    · exact block5633.2.1
    · exact block5634.2.1
    · exact block5635.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([20915745219627861012, 1795538626500882069, 183114938514565909, 10478786703667947, 252963114076779] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5631.2.2
    · exact block5632.2.2
    · exact block5633.2.2
    · exact block5634.2.2
    · exact block5635.2.2


theorem block5629 : Check 13 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
    68311849368268250399 69208800068856300580 70124269100138703052 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([39203926546728630471, 3047015424663905806, 190410140941425229, 5060946889015656, 358824104187] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5630.1
    · exact block5636.1
    · exact block5637.1
    · exact block5638.1
    · exact block5639.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([39604268396778206780, 3099031671969630033, 193666817815138266, 5133404086646904, 358624064639] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5630.2.1
    · exact block5636.2.1
    · exact block5637.2.1
    · exact block5638.2.1
    · exact block5639.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 22 1 start)))
      (fun i => ([40014181340327102148, 3151991471513156060, 196980372988394229, 5206915662459536, 358424136611] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5630.2.2
    · exact block5636.2.2
    · exact block5637.2.2
    · exact block5638.2.2
    · exact block5639.2.2


theorem block5592 : Check 14 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
    3251786170206715898262 3263756965089807112453 3277054340653126796097 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([2397546310816013277872, 68311849368268250399, 3992113745146841838, 141146440167686741, 1655394452043005, 395910392751975] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5593.1
    · exact block5629.1
    · exact block5640.1
    · exact block5641.1
    · exact block5642.1
    · exact block5643.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([2397837385417959549645, 69208800068856300580, 4055957747738684560, 143106904978807544, 1653501828460069, 388641536117674] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5593.2.1
    · exact block5629.2.1
    · exact block5640.2.1
    · exact block5641.2.1
    · exact block5642.2.1
    · exact block5643.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 15 1 (many cos48 48 22 1 start))
      (fun i => ([2399224834794881010609, 70124269100138703052, 4120870583000481013, 145095526251977100, 1651765504667605, 381506134623064] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5593.2.2
    · exact block5629.2.2
    · exact block5640.2.2
    · exact block5641.2.2
    · exact block5642.2.2
    · exact block5643.2.2


theorem block5646 : Check 12 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
    36552843416937186969 36977832171842833282 37411268245162398661 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([18428746418036160441, 1749607634984541210, 161178585820594840, 8023198725655905, 137968756839483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5647.1
    · exact block5648.1
    · exact block5649.1
    · exact block5650.1
    · exact block5651.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([18557701586428976306, 1777552059159464466, 164008283435588312, 8165110267776411, 139486319698538] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5647.2.1
    · exact block5648.2.1
    · exact block5649.2.1
    · exact block5650.2.1
    · exact block5651.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([18689913485177930533, 1805981458218116701, 166889224015842521, 8309543395743074, 141020574720978] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5647.2.2
    · exact block5648.2.2
    · exact block5649.2.2
    · exact block5650.2.2
    · exact block5651.2.2


theorem block5645 : Check 13 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
    63398255199383087673 64248789423103055794 65114859002096103533 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([36552843416937186969, 2868623773374379596, 158007649057138220, 3243750746585037, 27374636801592] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5646.1
    · exact block5652.1
    · exact block5653.1
    · exact block5654.1
    · exact block5655.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([36977832171842833282, 2914312511526838270, 160457569676929802, 3282488173447586, 27241578054897] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5646.2.1
    · exact block5652.2.1
    · exact block5653.2.1
    · exact block5654.2.1
    · exact block5655.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([37411268245162398661, 2960769293973676247, 162946182326954258, 3321696332512892, 27109166061260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5646.2.2
    · exact block5652.2.2
    · exact block5653.2.2
    · exact block5654.2.2
    · exact block5655.2.2


theorem block5644 : Check 14 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
    94191104267755370705 95484393746451820434 96799969306979281237 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([63398255199383087673, 3522966133021954073, 105884999692144022, 1821467414828339, 599565894417942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5645.1
    · exact block5656.1
    · exact block5657.1
    · exact block5658.1
    · exact block5659.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([64248789423103055794, 3574647259713846245, 107143346034005539, 1800286498453704, 586048304458951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5645.2.1
    · exact block5656.2.1
    · exact block5657.2.1
    · exact block5658.2.1
    · exact block5659.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 2 (many cos48 48 22 1 start))
      (fun i => ([65114859002096103533, 3627120928993480799, 108418100374718964, 1779471759658710, 572835477062341] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5645.2.2
    · exact block5656.2.2
    · exact block5657.2.2
    · exact block5658.2.2
    · exact block5659.2.2


theorem block5431 : Check 15 6 (many cos48 48 22 1 start)
    468611220277236567655176 505552956482158660471141 549735501552481996739894 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 6 (many cos48 48 22 1 start)
      (fun i => ([423354604481225784993204, 3251786170206715898262, 94191104267755370705, 3516868888741987431, 79310574628187497, 9767403716520774, 1665560028354120] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5432.1
    · exact block5592.1
    · exact block5644.1
    · exact block5660.1
    · exact block5661.1
    · exact block5662.1
    · exact block5663.1
  · refine merge cos48 48 (charge 2240 4 2) 14 6 (many cos48 48 22 1 start)
      (fun i => ([460068236259056516597441, 3263756965089807112453, 95484393746451820434, 3560415323831136970, 79070604600178113, 9515623611478263, 1603446670637647] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5432.2.1
    · exact block5592.2.1
    · exact block5644.2.1
    · exact block5660.2.1
    · exact block5661.2.1
    · exact block5662.2.1
    · exact block5663.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 6 (many cos48 48 22 1 start)
      (fun i => ([504005313774384138903086, 3277054340653126796097, 96799969306979281237, 3604592750673843081, 78849462035983689, 9270975337549951, 1543649692481883] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5432.2.2
    · exact block5592.2.2
    · exact block5644.2.2
    · exact block5660.2.2
    · exact block5661.2.2
    · exact block5662.2.2
    · exact block5663.2.2


theorem block5670 : Check 9 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    665309099825717501768 668008080278346962381 671219630548225015296 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([431233465867374673100, 18650166671660160174, 1120842439728051212, 33911859900924094, 301212015502299, 100746853283344] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5671.1
    · exact block5672.1
    · exact block5673.1
    · exact block5674.1
    · exact block5675.1
    · exact block5676.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([437434439892805146809, 18367864613129603778, 1104629729590303452, 33530758745593071, 301127420987047, 101693040850946] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5671.2.1
    · exact block5672.2.1
    · exact block5673.2.1
    · exact block5674.2.1
    · exact block5675.2.1
    · exact block5676.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([444091868062063409202, 18090187088978591711, 1088654907596158387, 33154081656729605, 301050253983415, 102648114759747] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5671.2.2
    · exact block5672.2.2
    · exact block5673.2.2
    · exact block5674.2.2
    · exact block5675.2.2
    · exact block5676.2.2


theorem block5669 : Check 10 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    935888970065026911316 935000819427567155133 934676293741793185722 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([665309099825717501768, 24033287374456379530, 719574859531644019, 14763560036493329, 3317299283182456, 547917747055959] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5670.1
    · exact block5677.1
    · exact block5678.1
    · exact block5679.1
    · exact block5680.1
    · exact block5681.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([668008080278346962381, 23703540230702909744, 712043859776136046, 14853527074613654, 3367256245981620, 559993296813486] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5670.2.1
    · exact block5677.2.1
    · exact block5678.2.1
    · exact block5679.2.1
    · exact block5680.2.1
    · exact block5681.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([671219630548225015296, 23378521376268774093, 704602009742380231, 14945148185407165, 3418030837646723, 572334979403413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5670.2.2
    · exact block5677.2.2
    · exact block5678.2.2
    · exact block5679.2.2
    · exact block5680.2.2
    · exact block5681.2.2


theorem block5668 : Check 11 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    1198376624312522110274 1195183117870300447757 1192593175849331235684 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([935888970065026911316, 23278897180984130907, 578366813598257012, 72040862992249932, 9710015305653970, 748113434103039] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5669.1
    · exact block5682.1
    · exact block5683.1
    · exact block5684.1
    · exact block5685.1
    · exact block5686.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([935000819427567155133, 23026927457358657704, 580866745477012228, 73255458217550562, 9917001585042976, 767414558085732] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5669.2.1
    · exact block5682.2.1
    · exact block5683.2.1
    · exact block5684.2.1
    · exact block5685.2.1
    · exact block5686.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([934676293741793185722, 22778380882592384933, 583454866104177345, 74492560092544500, 10128537417208451, 787213645839711] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5669.2.2
    · exact block5682.2.2
    · exact block5683.2.2
    · exact block5684.2.2
    · exact block5685.2.2
    · exact block5686.2.2


theorem block5667 : Check 12 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    1513680724248370886344 1511164922245435751597 1509313092706290906326 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([1198376624312522110274, 24359503371420483779, 1442146507926456457, 164103785477466230, 11043899119043532, 355973027028095] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5668.1
    · exact block5687.1
    · exact block5688.1
    · exact block5689.1
    · exact block5690.1
    · exact block5691.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([1195183117870300447757, 24308833931798832108, 1465099921597536957, 167199943822005272, 11273495313240018, 362283200808790] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5668.2.1
    · exact block5687.2.1
    · exact block5688.2.1
    · exact block5689.2.1
    · exact block5690.2.1
    · exact block5691.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([1192593175849331235684, 24261954355702620013, 1488483511886747118, 170357538004118212, 11507890208795564, 368705232202616] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5668.2.2
    · exact block5687.2.2
    · exact block5688.2.2
    · exact block5689.2.2
    · exact block5690.2.2
    · exact block5691.2.2


theorem block5692 : Check 12 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
    37784727085312806105 38126659123899395868 38477242575860324877 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([20603988064632259353, 1608210433148518615, 166652405249835881, 9734238358018558, 243887627483927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5693.1
    · exact block5694.1
    · exact block5695.1
    · exact block5696.1
    · exact block5697.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([20657329334095163396, 1634336972336301223, 169713239997474844, 9923652494281570, 247460709838512] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5693.2.1
    · exact block5694.2.1
    · exact block5695.2.1
    · exact block5696.2.1
    · exact block5697.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([20714017710243717861, 1660936033136569256, 172832612241528011, 10116766515363735, 251086139733824] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5693.2.2
    · exact block5694.2.2
    · exact block5695.2.2
    · exact block5696.2.2
    · exact block5697.2.2


theorem block5666 : Check 13 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    2020481739807991122250 2023538880823410798325 2027384635855625913664 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([1513680724248370886344, 37784727085312806105, 2850499770155994947, 181724174107959178, 4947705482297227, 110407245768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5667.1
    · exact block5692.1
    · exact block5698.1
    · exact block5699.1
    · exact block5700.1
    · exact block5701.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([1511164922245435751597, 38126659123899395868, 2898111879499441690, 184768569930973297, 5017537907324987, 110373111179] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5667.2.1
    · exact block5692.2.1
    · exact block5698.2.1
    · exact block5699.2.1
    · exact block5700.2.1
    · exact block5701.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([1509313092706290906326, 38477242575860324877, 2946570896045625355, 187865103341424144, 5088371884315303, 110338987144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5667.2.2
    · exact block5692.2.2
    · exact block5698.2.2
    · exact block5699.2.2
    · exact block5700.2.2
    · exact block5701.2.2


theorem block5703 : Check 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
    35820710988396084479 36220762384622058708 36628871446207223680 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([18262789625777736159, 1689941616854468298, 157576819732643288, 7947008676486430, 140029784474829] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5704.1
    · exact block5705.1
    · exact block5706.1
    · exact block5707.1
    · exact block5708.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([18378678795756588772, 1716670759901760244, 160319690064824220, 8086863856970975, 141581542033469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5704.2.1
    · exact block5705.2.1
    · exact block5706.2.1
    · exact block5707.2.1
    · exact block5708.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([18497681066576435144, 1743860169542028691, 163111853834411042, 8229191354352964, 143150495587447] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5704.2.2
    · exact block5705.2.2
    · exact block5706.2.2
    · exact block5707.2.2
    · exact block5708.2.2


theorem block5702 : Check 13 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
    61963576523073076967 62774638510201200252 63600552252487376864 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([35820710988396084479, 2788465204140475688, 155451712231003743, 3247069470133267, 24786560302038] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5703.1
    · exact block5709.1
    · exact block5710.1
    · exact block5711.1
    · exact block5712.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([36220762384622058708, 2832509507041613593, 157844180019775486, 3285781196785927, 24671904654467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5703.2.1
    · exact block5709.2.1
    · exact block5710.2.1
    · exact block5711.2.1
    · exact block5712.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([36628871446207223680, 2877288627652681726, 160274169341457692, 3324962387305270, 24557779371633] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5703.2.2
    · exact block5709.2.2
    · exact block5710.2.2
    · exact block5711.2.2
    · exact block5712.2.2


theorem block5665 : Check 14 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    2786205079208394340712 2799471529596636199581 2813706887330003323616 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([2020481739807991122250, 61963576523073076967, 3439030749234015007, 104583504821930162, 1763895695400744, 579754966418001] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5666.1
    · exact block5702.1
    · exact block5713.1
    · exact block5714.1
    · exact block5715.1
    · exact block5716.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([2023538880823410798325, 62774638510201200252, 3489074459415153376, 105820126952150477, 1744179491794616, 566899346614258] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5666.2.1
    · exact block5702.2.1
    · exact block5713.2.1
    · exact block5714.2.1
    · exact block5715.2.1
    · exact block5716.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([2027384635855625913664, 63600552252487376864, 3539879702701366720, 107072727357897608, 1724801644103680, 554328790277171] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5666.2.2
    · exact block5702.2.2
    · exact block5713.2.2
    · exact block5714.2.2
    · exact block5715.2.2
    · exact block5716.2.2


theorem block5719 : Check 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
    33463953952410911213 33862206455593076983 34267400765006251090 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([16631583222262739989, 1661749635090908074, 139387577114104619, 6003128032548830, 60731352552076] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5720.1
    · exact block5721.1
    · exact block5722.1
    · exact block5723.1
    · exact block5724.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([16774460526948800503, 1686580676005950496, 141627652140436688, 6095565296996842, 61173732643316] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5720.2.1
    · exact block5721.2.1
    · exact block5722.2.1
    · exact block5723.2.1
    · exact block5724.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([16920152226485621682, 1711811127254076521, 143904651822259787, 6189436480993075, 61619335125247] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5720.2.2
    · exact block5721.2.2
    · exact block5722.2.2
    · exact block5723.2.2
    · exact block5724.2.2


theorem block5718 : Check 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
    56923727192826941909 57661213023144047855 58410781147681452290 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([33463953952410911213, 2553669407594814390, 123657971053891893, 1911163199316033, 91840749124818] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5719.1
    · exact block5725.1
    · exact block5726.1
    · exact block5727.1
    · exact block5728.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([33862206455593076983, 2590904012704057671, 125358461924500444, 1928593254720824, 91024723714530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5719.2.1
    · exact block5725.2.1
    · exact block5726.2.1
    · exact block5727.2.1
    · exact block5728.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([34267400765006251090, 2628709078848568157, 127082752361045861, 1946195001238170, 90215948870865] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5719.2.2
    · exact block5725.2.2
    · exact block5726.2.2
    · exact block5727.2.2
    · exact block5728.2.2


theorem block5717 : Check 14 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
    82405974417898186669 83469063952285025447 84548788796476838138 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([56923727192826941909, 2944429828387379956, 76192357682798113, 2663100595944328, 810799657176994] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5718.1
    · exact block5729.1
    · exact block5730.1
    · exact block5731.1
    · exact block5732.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([57661213023144047855, 2983265577299227547, 76889285199217754, 2617192577182127, 789581468506441] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5718.2.1
    · exact block5729.2.1
    · exact block5730.2.1
    · exact block5731.2.1
    · exact block5732.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 22 1 start)))
      (fun i => ([58410781147681452290, 3022638580245314788, 77595308405788331, 2572153385004957, 768918548361811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5718.2.2
    · exact block5729.2.2
    · exact block5730.2.2
    · exact block5731.2.2
    · exact block5732.2.2


theorem block5664 : Check 15 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
    3731004814396681693850 3755955694113922889819 3782062183953299425764 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([2786205079208394340712, 82405974417898186669, 2834192688432024458, 78262865379780019, 13130833286232367, 1899611835734914] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5665.1
    · exact block5717.1
    · exact block5733.1
    · exact block5734.1
    · exact block5735.1
    · exact block5736.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([2799471529596636199581, 83469063952285025447, 2863114394158713319, 77361987911391417, 12770255964700167, 1824053687518009] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5665.2.1
    · exact block5717.2.1
    · exact block5733.2.1
    · exact block5734.2.1
    · exact block5735.2.1
    · exact block5736.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 16 1 (many cos48 48 22 1 start))
      (fun i => ([2813706887330003323616, 84548788796476838138, 2892463692041521510, 76489552858022269, 12420608989653326, 1751500907900399] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5665.2.2
    · exact block5717.2.2
    · exact block5733.2.2
    · exact block5734.2.2
    · exact block5735.2.2
    · exact block5736.2.2


theorem block5740 : Check 12 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
    30369716649660379483 30725434703944796686 31086663162553219687 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([15152785640536392763, 1536168745481224974, 116362163824657980, 4208067811817159, 14433969015395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5741.1
    · exact block5742.1
    · exact block5743.1
    · exact block5744.1
    · exact block5745.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([15296455575946566062, 1557392013050753978, 118049601454151490, 4263150831158545, 14485130968100] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5741.2.1
    · exact block5742.2.1
    · exact block5743.2.1
    · exact block5744.2.1
    · exact block5745.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([15442506577026360183, 1578928571624978303, 119762024870154833, 4318963501720158, 14536474267002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5741.2.2
    · exact block5742.2.2
    · exact block5743.2.2
    · exact block5744.2.2
    · exact block5745.2.2


theorem block5739 : Check 13 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
    50260055826240372947 50875168168047982934 51499333770667146975 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([30369716649660379483, 2204719819371986418, 92236723237908677, 1119933858213925, 191336276965517] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5740.1
    · exact block5746.1
    · exact block5747.1
    · exact block5748.1
    · exact block5749.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([30725434703944796686, 2233816190710342727, 93341462871989270, 1124582288853651, 188887265586570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5740.2.1
    · exact block5746.2.1
    · exact block5747.2.1
    · exact block5748.2.1
    · exact block5749.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([31086663162553219687, 2263314625321581550, 94459701568000535, 1129289196982764, 186469600363350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5740.2.2
    · exact block5746.2.2
    · exact block5747.2.2
    · exact block5748.2.2
    · exact block5749.2.2


theorem block5738 : Check 14 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
    70791604451640169291 71632129139162760398 72484685798416486439 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([50260055826240372947, 2381997996774716259, 55228852917630408, 4171442526789101, 1036626270105328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5739.1
    · exact block5750.1
    · exact block5751.1
    · exact block5752.1
    · exact block5753.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([50875168168047982934, 2409761928448091629, 55497105627564530, 4088716369074757, 1006005291131468] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5739.2.1
    · exact block5750.2.1
    · exact block5751.2.1
    · exact block5752.2.1
    · exact block5753.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([51499333770667146975, 2437871119971798137, 55771399850352298, 4007776572709042, 976288827488117] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5739.2.2
    · exact block5750.2.2
    · exact block5751.2.2
    · exact block5752.2.2
    · exact block5753.2.2


theorem block5737 : Check 15 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
    91632024074316262627 92547566739808383550 93479325264469499943 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([70791604451640169291, 2262971580717430877, 90092164632762780, 16897229390540605, 2107730328315015] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5738.1
    · exact block5754.1
    · exact block5755.1
    · exact block5756.1
    · exact block5757.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([71632129139162760398, 2279444479592787018, 88441577363706450, 16405363833012951, 2019516532372361] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5738.2.1
    · exact block5754.2.1
    · exact block5755.2.1
    · exact block5756.2.1
    · exact block5757.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 2 (many cos48 48 22 1 start))
      (fun i => ([72484685798416486439, 2296233197882003899, 86836570631783375, 15929258517396966, 1934994704842400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5738.2.2
    · exact block5754.2.2
    · exact block5755.2.2
    · exact block5756.2.2
    · exact block5757.2.2


theorem block5430 : Check 16 6 (many cos48 48 22 1 start)
    519396235826257520835988 556687406473426762923953 601234453375311044753162 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 6 (many cos48 48 22 1 start)
      (fun i => ([468611220277236567655176, 3731004814396681693850, 91632024074316262627, 2787556776002507860, 259870483909791054, 33853632258118775, 2475532960737213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5431.1
    · exact block5664.1
    · exact block5737.1
    · exact block5758.1
    · exact block5759.1
    · exact block5760.1
    · exact block5761.1
  · refine merge cos48 48 (charge 2240 4 2) 15 6 (many cos48 48 22 1 start)
      (fun i => ([505552956482158660471141, 3755955694113922889819, 92547566739808383550, 2769341404693945299, 252543176230804578, 32663592034031933, 2363449930723192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5431.2.1
    · exact block5664.2.1
    · exact block5737.2.1
    · exact block5758.2.1
    · exact block5759.2.1
    · exact block5760.2.1
    · exact block5761.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 6 (many cos48 48 22 1 start)
      (fun i => ([549735501552481996739894, 3782062183953299425764, 93479325264469499943, 2752134955784849597, 245452420584646306, 31518298919115406, 2256441608182822] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5431.2.2
    · exact block5664.2.2
    · exact block5737.2.2
    · exact block5758.2.2
    · exact block5759.2.2
    · exact block5760.2.2
    · exact block5761.2.2


theorem block5769 : Check 9 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    566762255886325338504 568952926078780491672 571521174014765577148 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([371035692455011466778, 15763089190022101343, 902241689550580953, 24764342842747791, 262799954891420, 119766414327603] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5770.1
    · exact block5771.1
    · exact block5772.1
    · exact block5773.1
    · exact block5774.1
    · exact block5775.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([375904787932148436260, 15544293778984493734, 890462356945321345, 24521666371320490, 263762282519561, 120993333345631] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5770.2.1
    · exact block5771.2.1
    · exact block5772.2.1
    · exact block5773.2.1
    · exact block5774.2.1
    · exact block5775.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([381112200949468417644, 15328779619016614652, 878839224558731631, 24281472203913367, 264733327359055, 122232821248562] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5770.2.2
    · exact block5771.2.2
    · exact block5772.2.2
    · exact block5773.2.2
    · exact block5774.2.2
    · exact block5775.2.2


theorem block5768 : Check 10 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    786104714000578367030 785676947398866512734 785660942588372799510 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([566762255886325338504, 19590206491330805855, 549466583980438867, 14565232340763416, 3496648406654494, 524355685436953] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5769.1
    · exact block5776.1
    · exact block5777.1
    · exact block5778.1
    · exact block5779.1
    · exact block5780.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([568952926078780491672, 19346523107145048687, 544565133200196014, 14689037437866857, 3549010843479447, 535658066249666] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5769.2.1
    · exact block5776.2.1
    · exact block5777.2.1
    · exact block5778.2.1
    · exact block5779.2.1
    · exact block5780.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([571521174014765577148, 19106019792600696121, 539717779480748026, 14814642536606000, 3602219190984743, 547204067596271] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5769.2.2
    · exact block5776.2.2
    · exact block5777.2.2
    · exact block5778.2.2
    · exact block5779.2.2
    · exact block5780.2.2


theorem block5767 : Check 11 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    999805751878266983058 997892120823062439340 996418133458118832564 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([786104714000578367030, 18627609274123286234, 522558229451740293, 72299471290063239, 8977884310181904, 638359698954079] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5768.1
    · exact block5781.1
    · exact block5782.1
    · exact block5783.1
    · exact block5784.1
    · exact block5785.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([785676947398866512734, 18454076705744299687, 526072675006637025, 73472175623690006, 9160143078719876, 653558446708068] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5768.2.1
    · exact block5781.2.1
    · exact block5782.2.1
    · exact block5783.2.1
    · exact block5784.2.1
    · exact block5785.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([785660942588372799510, 18282810779514686883, 529668038653106824, 74665673668127404, 9346197812832844, 669119062439732] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5768.2.2
    · exact block5781.2.2
    · exact block5782.2.2
    · exact block5783.2.2
    · exact block5784.2.2
    · exact block5785.2.2


theorem block5766 : Check 12 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    1274297442105539326994 1273471216691175675290 1273133371390990432004 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([999805751878266983058, 20638724042815943944, 1386532709908886398, 148851013479523538, 9092204479476868, 240123938669253] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5767.1
    · exact block5786.1
    · exact block5787.1
    · exact block5788.1
    · exact block5789.1
    · exact block5790.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([997892120823062439340, 20639993655037632087, 1407816582060076819, 151470506113910894, 9263248554048103, 243614434285080] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5767.2.1
    · exact block5786.2.1
    · exact block5787.2.1
    · exact block5788.2.1
    · exact block5789.2.1
    · exact block5790.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([996418133458118832564, 20644238020209304004, 1429472303155446245, 154138183660508041, 9437524129088523, 247155668530765] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5767.2.2
    · exact block5786.2.2
    · exact block5787.2.2
    · exact block5788.2.2
    · exact block5789.2.2
    · exact block5790.2.2


theorem block5791 : Check 12 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    33939361542165300818 34270188421101352413 34608056904515440598 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([17953561226174612626, 1525328654118800192, 147242882037922314, 7719024023414101, 145821586306243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5792.1
    · exact block5793.1
    · exact block5794.1
    · exact block5795.1
    · exact block5796.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([18032806584140761749, 1548741013728497341, 149741839582661660, 7852813889651060, 147470792493636] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5792.2.1
    · exact block5793.2.1
    · exact block5794.2.1
    · exact block5795.2.1
    · exact block5796.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([18114811966172785174, 1572547479748583255, 152284709781594857, 7988932724467835, 149138650796381] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5792.2.2
    · exact block5793.2.2
    · exact block5794.2.2
    · exact block5795.2.2
    · exact block5796.2.2


theorem block5765 : Check 13 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    1728328146978282338870 1732571576627817336068 1737402360234186835344 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([1274297442105539326994, 33939361542165300818, 2563373978583650042, 148016089589516599, 3253305152387943, 18085262238708] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5766.1
    · exact block5791.1
    · exact block5797.1
    · exact block5798.1
    · exact block5799.1
    · exact block5800.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([1273471216691175675290, 34270188421101352413, 2602874419388500163, 150244662357802058, 3291869006505225, 18013779485859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5766.2.1
    · exact block5791.2.1
    · exact block5797.2.1
    · exact block5798.2.1
    · exact block5799.2.1
    · exact block5800.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([1273133371390990432004, 34608056904515440598, 2643019397450901822, 152507474202901062, 3330897515464366, 17942579271570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5766.2.2
    · exact block5791.2.2
    · exact block5797.2.2
    · exact block5798.2.2
    · exact block5799.2.2
    · exact block5800.2.2


theorem block5802 : Check 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    32274565715636463528 32636805055520588158 33005474667084374063 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([16283190030143402256, 1569236381015189294, 135173438355201663, 6007834930456367, 66962442006454] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5803.1
    · exact block5804.1
    · exact block5805.1
    · exact block5806.1
    · exact block5807.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([16405751434344333646, 1592377509130660893, 137322774051428931, 6100230482735795, 67474715570474] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5803.2.1
    · exact block5804.2.1
    · exact block5805.2.1
    · exact block5806.2.1
    · exact block5807.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([16530907768023229071, 1615886982333400552, 139507223729804482, 6194056760902025, 67990908110513] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5803.2.2
    · exact block5804.2.2
    · exact block5805.2.2
    · exact block5806.2.2
    · exact block5807.2.2


theorem block5801 : Check 13 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    54829244571012890856 55514291052726429630 56210614034662679815 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([32274565715636463528, 2445779446022516369, 121838648434977299, 1970484646257383, 78763504787809] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5802.1
    · exact block5808.1
    · exact block5809.1
    · exact block5810.1
    · exact block5811.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([32636805055520588158, 2481067931042329922, 123502009513908050, 1988889917585293, 78115198167470] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5802.2.1
    · exact block5808.2.1
    · exact block5809.2.1
    · exact block5810.2.1
    · exact block5811.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([33005474667084374063, 2516892082002866705, 125188495332014138, 2007477123197977, 77472227793596] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5802.2.2
    · exact block5808.2.2
    · exact block5809.2.2
    · exact block5810.2.2
    · exact block5811.2.2


theorem block5764 : Check 14 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    2396827043944947424310 2409462218845196400704 2422818699315221546862 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([1728328146978282338870, 54829244571012890856, 2848390070835925730, 75653898783056202, 2429358481658126, 755870060062545] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5765.1
    · exact block5801.1
    · exact block5812.1
    · exact block5813.1
    · exact block5814.1
    · exact block5815.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([1732571576627817336068, 55514291052726429630, 2885611319935397366, 76356976433484189, 2389304756592451, 736762421648203] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5765.2.1
    · exact block5801.2.1
    · exact block5812.2.1
    · exact block5813.2.1
    · exact block5814.2.1
    · exact block5815.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([1737402360234186835344, 56210614034662679815, 2923342676336012945, 77068907936982349, 2349982953028394, 718137805204254] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5765.2.2
    · exact block5801.2.2
    · exact block5812.2.2
    · exact block5813.2.2
    · exact block5814.2.2
    · exact block5815.2.2


theorem block5818 : Check 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    29920475381319130208 30264489044113523506 30613866302881854443 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([14976224212847821840, 1504059775898499774, 115623028630005242, 4267225212425744, 16816710347535] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5819.1
    · exact block5820.1
    · exact block5821.1
    · exact block5822.1
    · exact block5823.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([15112532073742414354, 1524775004896600405, 117297467416238625, 4323363008152212, 16881059231758] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5819.2.1
    · exact block5820.2.1
    · exact block5821.2.1
    · exact block5822.2.1
    · exact block5823.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([15251143755247508227, 1545795385253156516, 118996683539870191, 4380247818208547, 16945654346000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5819.2.2
    · exact block5820.2.2
    · exact block5821.2.2
    · exact block5822.2.2
    · exact block5823.2.2


theorem block5817 : Check 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    49587704476857716112 50187826563344980546 50796805854915087803 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([29920475381319130208, 2175688585162958676, 92596453873844662, 1141880459615459, 179084159684370] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5818.1
    · exact block5824.1
    · exact block5825.1
    · exact block5826.1
    · exact block5827.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([30264489044113523506, 2204353813254080366, 93706941561658674, 1147204936444628, 176866109548615] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5818.2.1
    · exact block5824.2.1
    · exact block5825.2.1
    · exact block5826.2.1
    · exact block5827.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([30613866302881854443, 2233414698319650567, 94831012095179701, 1152589584184429, 174675531113392] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5818.2.2
    · exact block5824.2.2
    · exact block5825.2.2
    · exact block5826.2.2
    · exact block5827.2.2


theorem block5816 : Check 14 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    69973008802563587656 70797559808432607674 71633911588083591403 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([49587704476857716112, 2364323199774197058, 55335628869671511, 3957944984755692, 1000587195499792] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5817.1
    · exact block5828.1
    · exact block5829.1
    · exact block5830.1
    · exact block5831.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([50187826563344980546, 2391880033295604505, 55623513114180812, 3880750016114163, 971541466674899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5817.2.1
    · exact block5828.2.1
    · exact block5829.2.1
    · exact block5830.2.1
    · exact block5831.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([50796805854915087803, 2419778897513839923, 55917290780998323, 3805192248750189, 943338897113651] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5817.2.2
    · exact block5828.2.2
    · exact block5829.2.2
    · exact block5830.2.2
    · exact block5831.2.2


theorem block5763 : Check 15 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    3194713922564506495782 3216099486076595388932 3238341339826139042604 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([2396827043944947424310, 69973008802563587656, 2245816105147195232, 86958393881649983, 16273481376497635, 2049886480736756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5764.1
    · exact block5816.1
    · exact block5832.1
    · exact block5833.1
    · exact block5834.1
    · exact block5835.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([2409462218845196400704, 70797559808432607674, 2262528007846382046, 85414442972765368, 15806315827980753, 1965254036185624] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5764.2.1
    · exact block5816.2.1
    · exact block5832.2.1
    · exact block5833.2.1
    · exact block5834.2.1
    · exact block5835.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([2422818699315221546862, 71633911588083591403, 2279547316469522394, 83912835049990666, 15353918286843138, 1884115761061926] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5764.2.2
    · exact block5816.2.2
    · exact block5832.2.2
    · exact block5833.2.2
    · exact block5834.2.2
    · exact block5835.2.2


theorem block5839 : Check 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    26726699242640275432 27021398931399968063 27320189003477701048 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([13598087070959438192, 1351285169267378184, 92911348677927443, 2764317778670013, 17522132045] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5840.1
    · exact block5841.1
    · exact block5842.1
    · exact block5843.1
    · exact block5844.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([13727081515521681327, 1368291521311335071, 94106796626802107, 2794432686114957, 17524292311] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5840.2.1
    · exact block5841.2.1
    · exact block5842.2.1
    · exact block5843.2.1
    · exact block5844.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([13857960340043981176, 1385525299819404341, 95317908228274733, 2824880843020189, 17526452844] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5840.2.2
    · exact block5841.2.2
    · exact block5842.2.2
    · exact block5843.2.2
    · exact block5844.2.2


theorem block5838 : Check 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    42877413369175745800 43359233235811479575 43847424607577884224 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([26726699242640275432, 1817822285936793439, 65634317594722213, 875994329420837, 305024889145185] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5839.1
    · exact block5845.1
    · exact block5846.1
    · exact block5847.1
    · exact block5848.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([27021398931399968063, 1839235170920534091, 66301622345305116, 872260644026653, 300103759441444] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5839.2.1
    · exact block5845.2.1
    · exact block5846.2.1
    · exact block5847.2.1
    · exact block5848.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([27320189003477701048, 1860911634653182334, 66975974152739051, 868592337803014, 295262024955677] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5839.2.2
    · exact block5845.2.2
    · exact block5846.2.2
    · exact block5847.2.2
    · exact block5848.2.2


theorem block5837 : Check 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    58947725586544659824 59571649378032327687 60203888321000729064 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([42877413369175745800, 1851842352619870626, 43514126868835181, 5987605543215626, 1226935885937790] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5838.1
    · exact block5849.1
    · exact block5850.1
    · exact block5851.1
    · exact block5852.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([43359233235811479575, 1870378661083470091, 43452937350387745, 5859856888468140, 1187558544550064] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5838.2.1
    · exact block5849.2.1
    · exact block5850.2.1
    · exact block5851.2.1
    · exact block5852.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([43847424607577884224, 1889124533547956665, 43398018902747746, 5735120989655605, 1149444981516641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5838.2.2
    · exact block5849.2.2
    · exact block5850.2.2
    · exact block5851.2.2
    · exact block5852.2.2


theorem block5836 : Check 15 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
    76770298770738672824 77364352448123204879 77971234613006324464 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([58947725586544659824, 1813090647396916209, 109864455568013674, 20175350299841634, 2218116361963929] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5837.1
    · exact block5853.1
    · exact block5854.1
    · exact block5855.1
    · exact block5856.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([59571649378032327687, 1819225972007220203, 107452439740172938, 19564680481181922, 2122935304446472] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5837.2.1
    · exact block5853.2.1
    · exact block5854.2.1
    · exact block5855.2.1
    · exact block5856.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 22 1 start)))
      (fun i => ([60203888321000729064, 1825638029949212251, 105106562904435040, 18974222690351978, 2031838538387071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5837.2.2
    · exact block5853.2.2
    · exact block5854.2.2
    · exact block5855.2.2
    · exact block5856.2.2


theorem block5762 : Check 16 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
    4098698431236948018054 4123828947090640666242 4150021926861368249532 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([3194713922564506495782, 76770298770738672824, 2712645145431366642, 309947901246332890, 36310193279217272, 2345862054878606] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5763.1
    · exact block5836.1
    · exact block5857.1
    · exact block5858.1
    · exact block5859.1
    · exact block5860.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([3216099486076595388932, 77364352448123204879, 2678214001823255749, 301045786875697443, 35024456618725331, 2242405635286770] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5763.2.1
    · exact block5836.2.1
    · exact block5857.2.1
    · exact block5858.2.1
    · exact block5859.2.1
    · exact block5860.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 17 1 (many cos48 48 22 1 start))
      (fun i => ([3238341339826139042604, 77971234613006324464, 2645051195185557016, 292433023977647565, 33786985017777864, 2143511815926479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5763.2.2
    · exact block5836.2.2
    · exact block5857.2.2
    · exact block5858.2.2
    · exact block5859.2.2
    · exact block5860.2.2


theorem block5865 : Check 12 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
    23030139586569385626 23264612383341683479 23501989292454174029 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([12046983197966940938, 1152971075828346516, 71100466493735240, 1649571340019621, 11893952837433] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5866.1
    · exact block5867.1
    · exact block5868.1
    · exact block5869.1
    · exact block5870.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([12157403492769842719, 1166025764626535147, 71898499210424700, 1664034358584249, 11855814666926] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5866.2.1
    · exact block5867.2.1
    · exact block5868.2.1
    · exact block5869.2.1
    · exact block5870.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([12269254792036317949, 1179236753317847060, 72705639525609306, 1678626264995689, 11817798787138] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5866.2.2
    · exact block5867.2.2
    · exact block5868.2.2
    · exact block5869.2.2
    · exact block5870.2.2


theorem block5864 : Check 13 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
    35711338174894445338 36073930254446178143 36440815579628911141 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([23030139586569385626, 1446399893522535585, 44485254495655205, 1105696749495383, 435689766574866] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5865.1
    · exact block5871.1
    · exact block5872.1
    · exact block5873.1
    · exact block5874.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([23264612383341683479, 1461395947338396820, 44847262027818385, 1093099052877756, 427302127349417] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5865.2.1
    · exact block5871.2.1
    · exact block5872.2.1
    · exact block5873.2.1
    · exact block5874.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([23501989292454174029, 1476554472851342809, 45212658218796622, 1080671616304427, 419075961945878] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5865.2.2
    · exact block5871.2.2
    · exact block5872.2.2
    · exact block5873.2.2
    · exact block5874.2.2


theorem block5863 : Check 14 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
    48158020926064443130 48595927046218955807 49039528352925600757 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([35711338174894445338, 1398622019437820692, 40594272921270290, 8155327711464131, 1404597424380819] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5864.1
    · exact block5875.1
    · exact block5876.1
    · exact block5877.1
    · exact block5878.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([36073930254446178143, 1409963062625208127, 40231228794429083, 7970002632281685, 1356419716987546] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5864.2.1
    · exact block5875.2.1
    · exact block5876.2.1
    · exact block5877.2.1
    · exact block5878.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([36440815579628911141, 1421429245039801549, 39877542975113001, 7789358421487591, 1309894505497643] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5864.2.2
    · exact block5875.2.2
    · exact block5876.2.2
    · exact block5877.2.2
    · exact block5878.2.2


theorem block5862 : Check 15 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
    64378307035175167890 64690102531077768303 65013102480345077757 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([48158020926064443130, 1515125159659672702, 138180916940642971, 23327963652331145, 2277999273957200] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5863.1
    · exact block5879.1
    · exact block5880.1
    · exact block5881.1
    · exact block5882.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([48595927046218955807, 1512342379523303050, 134892433865760934, 22598580122620926, 2178966998141003] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5863.2.1
    · exact block5879.2.1
    · exact block5880.2.1
    · exact block5881.2.1
    · exact block5882.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([49039528352925600757, 1509865215147040600, 131695792748044961, 21893923140158936, 2084239987811699] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5863.2.2
    · exact block5879.2.2
    · exact block5880.2.2
    · exact block5881.2.2
    · exact block5882.2.2


theorem block5861 : Check 16 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
    96996935406681252034 96608604998860904615 96254187079277093165 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([64378307035175167890, 2834042199112463429, 362383124410170081, 37959721233964510, 2149044579714403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5862.1
    · exact block5883.1
    · exact block5884.1
    · exact block5885.1
    · exact block5886.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([64690102531077768303, 2783507493455245611, 351905956483981090, 36617739699841117, 2058243383169345] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5862.2.1
    · exact block5883.2.1
    · exact block5884.2.1
    · exact block5885.2.1
    · exact block5886.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 2 (many cos48 48 22 1 start))
      (fun i => ([65013102480345077757, 2734582308477960348, 341769431677619026, 35325603484496150, 1971278708849950] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5862.2.2
    · exact block5883.2.2
    · exact block5884.2.2
    · exact block5885.2.2
    · exact block5886.2.2


theorem block5429 : Check 17 6 (many cos48 48 22 1 start)
    575532150339653292587316 613071996387043969074605 657883448538242725959462 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 6 (many cos48 48 22 1 start)
      (fun i => ([519396235826257520835988, 4098698431236948018054, 96996935406681252034, 6095136982418756715, 620474933522984552, 39198812342112875, 861577333083965] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5430.1
    · exact block5762.1
    · exact block5861.1
    · exact block5887.1
    · exact block5888.1
    · exact block5889.1
    · exact block5890.1
  · refine merge cos48 48 (charge 2240 4 2) 16 6 (many cos48 48 22 1 start)
      (fun i => ([556687406473426762923953, 4123828947090640666242, 96608604998860904615, 5939761557777245944, 601801027951266540, 37908846855952234, 838344513402020] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5430.2.1
    · exact block5762.2.1
    · exact block5861.2.1
    · exact block5887.2.1
    · exact block5888.2.1
    · exact block5889.2.1
    · exact block5890.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 6 (many cos48 48 22 1 start)
      (fun i => ([601234453375311044753162, 4150021926861368249532, 96254187079277093165, 5789323537238040705, 583740313609802366, 36662330056566993, 815738177135605] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5430.2.2
    · exact block5762.2.2
    · exact block5861.2.2
    · exact block5887.2.2
    · exact block5888.2.2
    · exact block5889.2.2
    · exact block5890.2.2


theorem block5899 : Check 9 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    493510852861209669889 495396325198381140512 497573385045573633845 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([326148107198211950831, 13591303304149995125, 747671772463765522, 18962782702493480, 270910575162111, 129570647959364] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5900.1
    · exact block5901.1
    · exact block5902.1
    · exact block5903.1
    · exact block5904.1
    · exact block5905.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([330152360114666992248, 13416467519681108512, 738736228231936959, 18798172334496542, 272456516832169, 130951547477747] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5900.2.1
    · exact block5901.2.1
    · exact block5902.2.1
    · exact block5903.2.1
    · exact block5904.2.1
    · exact block5905.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([334419438124221989639, 13244061320862807423, 729909281291310791, 18635077705721458, 274014192093232, 132347163936348] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5900.2.2
    · exact block5901.2.2
    · exact block5902.2.2
    · exact block5903.2.2
    · exact block5904.2.2
    · exact block5905.2.2


theorem block5898 : Check 10 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    676753492359415505023 676643662206674257262 676849659021208238283 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([493510852861209669889, 16419859017385525795, 439592745562059170, 14566382583242532, 3492688835239551, 487930887176367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5899.1
    · exact block5906.1
    · exact block5907.1
    · exact block5908.1
    · exact block5909.1
    · exact block5910.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([495396325198381140512, 16232255824260455215, 436224034306127231, 14704583311706807, 3543905128075849, 498072445651965] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5899.2.1
    · exact block5906.2.1
    · exact block5907.2.1
    · exact block5908.2.1
    · exact block5909.2.1
    · exact block5910.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([497573385045573633845, 16046911455165361439, 432891151629115662, 14844620284312203, 3595926783030954, 508424794653469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5899.2.2
    · exact block5906.2.2
    · exact block5907.2.2
    · exact block5908.2.2
    · exact block5909.2.2
    · exact block5910.2.2


theorem block5897 : Check 11 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    856795583374888722617 855682400029563609488 854905715057700042959 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([676753492359415505023, 15454514479609227313, 481636765324539496, 69585467579240143, 8093661668403404, 535789580871277] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5898.1
    · exact block5911.1
    · exact block5912.1
    · exact block5913.1
    · exact block5914.1
    · exact block5915.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([676643662206674257262, 15328979821630352993, 485465825825312649, 70661289669705779, 8248556498941402, 547465002548183] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5898.2.1
    · exact block5911.2.1
    · exact block5912.2.1
    · exact block5913.2.1
    · exact block5914.2.1
    · exact block5915.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([676849659021208238283, 15205052069041545710, 489367484113638233, 71755210718734718, 8406481112795457, 559394844012633] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5898.2.2
    · exact block5911.2.2
    · exact block5912.2.2
    · exact block5913.2.2
    · exact block5914.2.2
    · exact block5915.2.2


theorem block5896 : Check 12 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    1099201344965277139447 1099275035702698053956 1099724384402074121509 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([856795583374888722617, 17952109297894037295, 1294280733756381443, 131513234726605486, 7343074300469461, 154204344587200] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5897.1
    · exact block5916.1
    · exact block5917.1
    · exact block5918.1
    · exact block5919.1
    · exact block5920.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([855682400029563609488, 17977363989462097922, 1313103848184155142, 133655985060504426, 7467138850185891, 155998071626069] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5897.2.1
    · exact block5916.2.1
    · exact block5917.2.1
    · exact block5918.2.1
    · exact block5919.2.1
    · exact block5920.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([854905715057700042959, 18005002768425832251, 1332233065355752035, 135835054423988783, 7593308584160168, 157812663554955] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5897.2.2
    · exact block5916.2.2
    · exact block5917.2.2
    · exact block5918.2.2
    · exact block5919.2.2
    · exact block5920.2.2


theorem block5921 : Check 12 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
    30348850934867944426 30644858993905550009 30946434740810826300 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([15900115486125716386, 1401181314532712602, 126924862815392211, 5994449743658576, 79114569627483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5922.1
    · exact block5923.1
    · exact block5924.1
    · exact block5925.1
    · exact block5926.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([15984936770202284577, 1421283988044770714, 128900517299918845, 6086298176041114, 79772657108237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5922.2.1
    · exact block5923.2.1
    · exact block5924.2.1
    · exact block5925.2.1
    · exact block5926.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([16072010974169632116, 1441700208609144188, 130907880126562705, 6179562350996965, 80436218664555] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5922.2.2
    · exact block5923.2.2
    · exact block5924.2.2
    · exact block5925.2.2
    · exact block5926.2.2


theorem block5895 : Check 13 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    1502052119035979776595 1506482587425313641318 1511365051617707012053 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([1099201344965277139447, 30348850934867944426, 2243809197671060511, 118014861450011336, 2086031278903928, 57043652110979] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5896.1
    · exact block5921.1
    · exact block5927.1
    · exact block5928.1
    · exact block5929.1
    · exact block5930.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([1099275035702698053956, 30644858993905550009, 2275511489962525349, 119602420566260164, 2106199215815360, 56643827907231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5896.2.1
    · exact block5921.2.1
    · exact block5927.2.1
    · exact block5928.2.1
    · exact block5929.2.1
    · exact block5930.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([1099724384402074121509, 30946434740810826300, 2307686346980581917, 121211756679349499, 2126568701974148, 56246806108097] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5896.2.2
    · exact block5921.2.2
    · exact block5927.2.2
    · exact block5928.2.2
    · exact block5929.2.2
    · exact block5930.2.2


theorem block5932 : Check 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
    28714139793329989823 29023930471995304344 29338674706106823942 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([14568789883285419471, 1410783225750957106, 113205817159515662, 4429725874119030, 24579014795541] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5933.1
    · exact block5934.1
    · exact block5935.1
    · exact block5936.1
    · exact block5937.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([14683605453479441616, 1430023201263535574, 114837620634962763, 4488794654372200, 24692764285089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5933.2.1
    · exact block5934.2.1
    · exact block5935.2.1
    · exact block5936.2.1
    · exact block5937.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([14800518360212451990, 1449544756614462704, 116493512036642520, 4548659108002990, 24807040197135] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5933.2.2
    · exact block5934.2.2
    · exact block5935.2.2
    · exact block5936.2.2
    · exact block5937.2.2


theorem block5931 : Check 13 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
    47705891501713246215 48261813957990097768 48826034169786846374 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([28714139793329989823, 2088526874763953225, 93424210628830596, 1219268261244395, 146191926242228] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5932.1
    · exact block5938.1
    · exact block5939.1
    · exact block5940.1
    · exact block5941.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([29023930471995304344, 2115896801154024587, 94547847469306593, 1226495550266984, 144554993168438] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5932.2.1
    · exact block5938.2.1
    · exact block5939.2.1
    · exact block5940.2.1
    · exact block5941.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([29338674706106823942, 2143643109895183819, 95685262196137613, 1233790924560807, 142936389081459] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5932.2.2
    · exact block5938.2.2
    · exact block5939.2.2
    · exact block5940.2.2
    · exact block5941.2.2


theorem block5894 : Check 14 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    2076235901950516991097 2087322492921623267974 2098957903595142658273 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([1502052119035979776595, 47705891501713246215, 2309103619089741444, 55761896408207541, 3386954232035293, 900471331114621] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5895.1
    · exact block5931.1
    · exact block5942.1
    · exact block5943.1
    · exact block5944.1
    · exact block5945.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([1506482587425313641318, 48261813957990097768, 2335992156469601838, 56101568322706627, 3324165291849663, 875655264377258] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5895.2.1
    · exact block5931.2.1
    · exact block5942.2.1
    · exact block5943.2.1
    · exact block5944.2.1
    · exact block5945.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([1511365051617707012053, 48826034169786846374, 2363212649630483026, 56446806343995956, 3262638094153048, 851523102998160] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5895.2.2
    · exact block5931.2.2
    · exact block5942.2.2
    · exact block5943.2.2
    · exact block5944.2.2
    · exact block5945.2.2


theorem block5948 : Check 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
    26266064611737116863 26549110836351245804 26836145529846300874 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([13380249588001306623, 1318195156869176009, 93595071997903419, 2936226448969344, 799654106319] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5949.1
    · exact block5950.1
    · exact block5951.1
    · exact block5952.1
    · exact block5953.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([13500275431672553732, 1334806268393242341, 94806919865245036, 2968949238788899, 800320351732] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5949.2.1
    · exact block5950.2.1
    · exact block5951.2.1
    · exact block5952.2.1
    · exact block5953.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([13622111371217119498, 1351640205993489913, 96034764354209939, 3002042199555866, 800987152239] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5949.2.2
    · exact block5950.2.2
    · exact block5951.2.2
    · exact block5952.2.2
    · exact block5953.2.2


theorem block5947 : Check 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
    42360489566997226319 42831081904891861828 43307959819936935162 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([26266064611737116863, 1804380004128734078, 67820015752337290, 855524415962622, 270485178958623] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5948.1
    · exact block5954.1
    · exact block5955.1
    · exact block5956.1
    · exact block5957.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([26549110836351245804, 1825737188089955767, 68520756010900094, 853544938397396, 266373845665685] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5948.2.1
    · exact block5954.2.1
    · exact block5955.2.1
    · exact block5956.2.1
    · exact block5957.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([26836145529846300874, 1847358757022111441, 69228969468095531, 851617706728257, 262325004009112] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5948.2.2
    · exact block5954.2.2
    · exact block5955.2.2
    · exact block5956.2.2
    · exact block5957.2.2


theorem block5946 : Check 14 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
    58482810754615042479 59100324785473369532 59726059199134910850 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([42360489566997226319, 1861401821433766303, 43356542666949063, 5381994856326441, 1145359796153882] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5947.1
    · exact block5958.1
    · exact block5959.1
    · exact block5960.1
    · exact block5961.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([42831081904891861828, 1880284427151297381, 43356129215309056, 5270724312307289, 1109824013117379] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5947.2.1
    · exact block5958.2.1
    · exact block5959.2.1
    · exact block5960.2.1
    · exact block5961.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 22 1 start)))
      (fun i => ([43307959819936935162, 1899379909937721121, 43361256567787778, 5161990310349868, 1075390758631517] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5947.2.2
    · exact block5958.2.2
    · exact block5959.2.2
    · exact block5960.2.2
    · exact block5961.2.2


theorem block5893 : Check 15 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
    2742860170167724450007 2760203371454765074206 2778193947507575041589 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([2076235901950516991097, 58482810754615042479, 1803843481598028201, 100960432377147702, 18728685551295494, 2102874151889075] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5894.1
    · exact block5946.1
    · exact block5962.1
    · exact block5963.1
    · exact block5964.1
    · exact block5965.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([2087322492921623267974, 59100324785473369532, 1811295328802038606, 98839406829384851, 18177327097786852, 2014962879775951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5894.2.1
    · exact block5946.2.1
    · exact block5962.2.1
    · exact block5963.2.1
    · exact block5964.2.1
    · exact block5965.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 18 1 (many cos48 48 22 1 start))
      (fun i => ([2098957903595142658273, 59726059199134910850, 1819003627174193468, 96775301151039421, 17643743569709871, 1930726764237273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block5894.2.2
    · exact block5946.2.2
    · exact block5962.2.2
    · exact block5963.2.2
    · exact block5964.2.2
    · exact block5965.2.2

end C710.BallCount.Grid.Fast.Ball7
