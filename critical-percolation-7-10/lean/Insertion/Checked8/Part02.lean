module

public import Insertion.Checked8.Part01

@[expose] public section

namespace C710.BallCount.Grid.Fast.Ball8
open Finset

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem block1139 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))))
    1106369495442699668 1082707813896912363 1059558567386436004 := by decide +kernel

theorem block1140 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))))
    37126818590807109 36542478179007786 35967746040128264 := by decide +kernel

theorem block1141 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))))
    544338198628404 548202405340757 552118665947420 := by decide +kernel

theorem block1142 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))))
    370302396658552 376998567150759 383815824353896 := by decide +kernel

theorem block1135 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    9157949126954157652719 9468301693238581151722 9816094578018495441939 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
      (fun i => ([5949525727115619268671, 171919069940190985336, 15988946542268301768, 1106369495442699668, 37126818590807109, 544338198628404, 370302396658552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1136.1
    · exact block1137.1
    · exact block1138.1
    · exact block1139.1
    · exact block1140.1
    · exact block1141.1
    · exact block1142.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
      (fun i => ([6313257760107908260714, 169663120033193977779, 15615894416262570617, 1082707813896912363, 36542478179007786, 548202405340757, 376998567150759] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1136.2.1
    · exact block1137.2.1
    · exact block1138.2.1
    · exact block1139.2.1
    · exact block1140.2.1
    · exact block1141.2.1
    · exact block1142.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
      (fun i => ([6712324325872901192575, 167531205538220084365, 15251726414314535650, 1059558567386436004, 35967746040128264, 552118665947420, 383815824353896] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1136.2.2
    · exact block1137.2.2
    · exact block1138.2.2
    · exact block1139.2.2
    · exact block1140.2.2
    · exact block1141.2.2
    · exact block1142.2.2


theorem block1143 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    323479374097996098794 317384749617744721981 311448576442194917863 := by decide +kernel

theorem block1144 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    15502501902740759410 15230411711409890886 14963502014158603504 := by decide +kernel

theorem block1145 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    451456061661288298 450569671682279838 449800434668979628 := by decide +kernel

theorem block1146 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    64379559661880401 65977153540788911 67619426080448839 := by decide +kernel

theorem block1147 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    16054036921089611 16595914538636810 17156998844688236 := by decide +kernel

theorem block1148 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))))
    2313213943232410 2419175821546527 2529991517938607 := by decide +kernel

theorem block1134 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    14060766215260429906319 14282010298499062626622 14542940411216023340535 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
      (fun i => ([9157949126954157652719, 323479374097996098794, 15502501902740759410, 451456061661288298, 64379559661880401, 16054036921089611, 2313213943232410] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1135.1
    · exact block1143.1
    · exact block1144.1
    · exact block1145.1
    · exact block1146.1
    · exact block1147.1
    · exact block1148.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
      (fun i => ([9468301693238581151722, 317384749617744721981, 15230411711409890886, 450569671682279838, 65977153540788911, 16595914538636810, 2419175821546527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1135.2.1
    · exact block1143.2.1
    · exact block1144.2.1
    · exact block1145.2.1
    · exact block1146.2.1
    · exact block1147.2.1
    · exact block1148.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
      (fun i => ([9816094578018495441939, 311448576442194917863, 14963502014158603504, 449800434668979628, 67619426080448839, 17156998844688236, 2529991517938607] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1135.2.2
    · exact block1143.2.2
    · exact block1144.2.2
    · exact block1145.2.2
    · exact block1146.2.2
    · exact block1147.2.2
    · exact block1148.2.2


theorem block1149 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    391276688831956815426 385715154624855661364 380294338554370603310 := by decide +kernel

theorem block1150 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    15450396223582292410 15584139970146718226 15725611132547956569 := by decide +kernel

theorem block1151 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    2026343076896700790 2085568671243483194 2146731108956736432 := by decide +kernel

theorem block1152 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    305279843266990949 315760140103964329 326617944856185625 := by decide +kernel

theorem block1153 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    27162849850192164 28201253624551434 29279556713198608 := by decide +kernel

theorem block1154 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    1176288979432752 1214466429291942 1253882960451081 := by decide +kernel

theorem block1133 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    20085882859012319781807 20260606339777430966166 20477576349418313355435 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([14060766215260429906319, 391276688831956815426, 15450396223582292410, 2026343076896700790, 305279843266990949, 27162849850192164, 1176288979432752] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1134.1
    · exact block1149.1
    · exact block1150.1
    · exact block1151.1
    · exact block1152.1
    · exact block1153.1
    · exact block1154.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([14282010298499062626622, 385715154624855661364, 15584139970146718226, 2085568671243483194, 315760140103964329, 28201253624551434, 1214466429291942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1134.2.1
    · exact block1149.2.1
    · exact block1150.2.1
    · exact block1151.2.1
    · exact block1152.2.1
    · exact block1153.2.1
    · exact block1154.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([14542940411216023340535, 380294338554370603310, 15725611132547956569, 2146731108956736432, 326617944856185625, 29279556713198608, 1253882960451081] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1134.2.2
    · exact block1149.2.2
    · exact block1150.2.2
    · exact block1151.2.2
    · exact block1152.2.2
    · exact block1153.2.2
    · exact block1154.2.2


theorem block1156 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    300417867532786941254 297415057329744789362 294505330254246071050 := by decide +kernel

theorem block1157 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    15291945376773443483 15544405034459660020 15805941519856436372 := by decide +kernel

theorem block1158 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    2349557440315177156 2418011677916229076 2488651547290884484 := by decide +kernel

theorem block1159 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    307254973281823045 317481908982211293 328061520051391583 := by decide +kernel

theorem block1160 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    22871218805199923 23670169365062059 24497125259095123 := by decide +kernel

theorem block1161 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    664843572183350 681001800273774 697552734778075 := by decide +kernel

theorem block1155 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    573750989274400166964 576893533116381181530 580337820656797649010 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([300417867532786941254, 15291945376773443483, 2349557440315177156, 307254973281823045, 22871218805199923, 664843572183350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1156.1
    · exact block1157.1
    · exact block1158.1
    · exact block1159.1
    · exact block1160.1
    · exact block1161.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([297415057329744789362, 15544405034459660020, 2418011677916229076, 317481908982211293, 23670169365062059, 681001800273774] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1156.2.1
    · exact block1157.2.1
    · exact block1158.2.1
    · exact block1159.2.1
    · exact block1160.2.1
    · exact block1161.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([294505330254246071050, 15805941519856436372, 2488651547290884484, 328061520051391583, 24497125259095123, 697552734778075] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1156.2.2
    · exact block1157.2.2
    · exact block1158.2.2
    · exact block1159.2.2
    · exact block1160.2.2
    · exact block1161.2.2


theorem block1162 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    44919786809404984705 46104815108618766450 47326623561162133649 := by decide +kernel

theorem block1163 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    4469248761844812707 4594618911000431829 4723671692932612759 := by decide +kernel

theorem block1164 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    244509962946717163 250809311684649689 257274167471529213 := by decide +kernel

theorem block1165 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    4277284901529604 4292872273030642 4309699114048108 := by decide +kernel

theorem block1166 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    1644796512748953 1583833688685984 1525130393925834 := by decide +kernel

theorem block1132 : Check 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    30440770637549712636875 30745876501088013935766 31099685952607106705167 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([20085882859012319781807, 573750989274400166964, 44919786809404984705, 4469248761844812707, 244509962946717163, 4277284901529604, 1644796512748953] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1133.1
    · exact block1155.1
    · exact block1162.1
    · exact block1163.1
    · exact block1164.1
    · exact block1165.1
    · exact block1166.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([20260606339777430966166, 576893533116381181530, 46104815108618766450, 4594618911000431829, 250809311684649689, 4292872273030642, 1583833688685984] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1133.2.1
    · exact block1155.2.1
    · exact block1162.2.1
    · exact block1163.2.1
    · exact block1164.2.1
    · exact block1165.2.1
    · exact block1166.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([20477576349418313355435, 580337820656797649010, 47326623561162133649, 4723671692932612759, 257274167471529213, 4309699114048108, 1525130393925834] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1133.2.2
    · exact block1155.2.2
    · exact block1162.2.2
    · exact block1163.2.2
    · exact block1164.2.2
    · exact block1165.2.2
    · exact block1166.2.2


theorem block1169 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    237550411301776014654 236221525478237769087 234960595259098623134 := by decide +kernel

theorem block1170 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    15492453625457383357 15803470892290952209 16123982041275711562 := by decide +kernel

theorem block1171 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    2435689736941361248 2503545841411525928 2573447297546425285 := by decide +kernel

theorem block1172 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    278023345904012464 286613672987652733 295476349808324184 := by decide +kernel

theorem block1173 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    16945977916856698 17457395609778539 17984338897459608 := by decide +kernel

theorem block1174 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    239692800919590 243173877523414 246705510064985 := by decide +kernel

theorem block1168 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    513507753109303257984 518731535109483579305 524223057246497533034 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([237550411301776014654, 15492453625457383357, 2435689736941361248, 278023345904012464, 16945977916856698, 239692800919590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1169.1
    · exact block1170.1
    · exact block1171.1
    · exact block1172.1
    · exact block1173.1
    · exact block1174.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([236221525478237769087, 15803470892290952209, 2503545841411525928, 286613672987652733, 17457395609778539, 243173877523414] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1169.2.1
    · exact block1170.2.1
    · exact block1171.2.1
    · exact block1172.2.1
    · exact block1173.2.1
    · exact block1174.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([234960595259098623134, 16123982041275711562, 2573447297546425285, 295476349808324184, 17984338897459608, 246705510064985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1169.2.2
    · exact block1170.2.2
    · exact block1171.2.2
    · exact block1172.2.2
    · exact block1173.2.2
    · exact block1174.2.2


theorem block1175 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    44098285451567066829 45215821964988711780 46365117013497232332 := by decide +kernel

theorem block1176 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    3896353076538710873 3995167503800467725 4096592087342786548 := by decide +kernel

theorem block1177 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    168785524046086254 172362079467044887 176021146514080278 := by decide +kernel

theorem block1178 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    5396030401538795 5250228978778095 5109509692385976 := by decide +kernel

theorem block1179 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    3382127715788264 3203838910915343 3034948597351497 := by decide +kernel

theorem block1167 : Check 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    1124387483129237589562 1145007962432204535641 1166325481726813866498 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([513507753109303257984, 44098285451567066829, 3896353076538710873, 168785524046086254, 5396030401538795, 3382127715788264] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1168.1
    · exact block1175.1
    · exact block1176.1
    · exact block1177.1
    · exact block1178.1
    · exact block1179.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([518731535109483579305, 45215821964988711780, 3995167503800467725, 172362079467044887, 5250228978778095, 3203838910915343] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1168.2.1
    · exact block1175.2.1
    · exact block1176.2.1
    · exact block1177.2.1
    · exact block1178.2.1
    · exact block1179.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([524223057246497533034, 46365117013497232332, 4096592087342786548, 176021146514080278, 5109509692385976, 3034948597351497] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1168.2.2
    · exact block1175.2.2
    · exact block1176.2.2
    · exact block1177.2.2
    · exact block1178.2.2
    · exact block1179.2.2


theorem block1180 : Check 10 4 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    70451209515965299240 72020608566169383656 73631097933315720653 := by decide +kernel

theorem block1181 : Check 10 3 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    3343864760340923981 3361579690112824414 3382201780695547731 := by decide +kernel

theorem block1182 : Check 10 2 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    374634452786866359 351722740827705346 330563109692491688 := by decide +kernel

theorem block1183 : Check 10 1 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    125673750383737163 114206971086593430 103898679136090245 := by decide +kernel

theorem block1184 : Check 10 0 (many cos30 30 11 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    27249506608153383 23369907901485203 20042659970969348 := by decide +kernel

theorem block1131 : Check 11 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    48811296964878476780947 49452898185015653563650 50155176317197573349715 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([30440770637549712636875, 1124387483129237589562, 70451209515965299240, 3343864760340923981, 374634452786866359, 125673750383737163, 27249506608153383] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1132.1
    · exact block1167.1
    · exact block1180.1
    · exact block1181.1
    · exact block1182.1
    · exact block1183.1
    · exact block1184.1
  · refine merge cos30 30 (charge 832 3 2) 10 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([30745876501088013935766, 1145007962432204535641, 72020608566169383656, 3361579690112824414, 351722740827705346, 114206971086593430, 23369907901485203] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1132.2.1
    · exact block1167.2.1
    · exact block1180.2.1
    · exact block1181.2.1
    · exact block1182.2.1
    · exact block1183.2.1
    · exact block1184.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([31099685952607106705167, 1166325481726813866498, 73631097933315720653, 3382201780695547731, 330563109692491688, 103898679136090245, 20042659970969348] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1132.2.2
    · exact block1167.2.2
    · exact block1180.2.2
    · exact block1181.2.2
    · exact block1182.2.2
    · exact block1183.2.2
    · exact block1184.2.2


theorem block1188 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    197592027853402236805 197156616291067098410 196774833464741812323 := by decide +kernel

theorem block1189 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    15174328046867565752 15488445086754320154 15811216919260952472 := by decide +kernel

theorem block1190 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    2299234818517187352 2358746627049904443 2419908817884483734 := by decide +kernel

theorem block1191 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    231438119271127665 237858720809634344 244460959430305242 := by decide +kernel

theorem block1192 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    11208891519941507 11489037569439015 11776270050014257 := by decide +kernel

theorem block1193 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    23324362435870 23429508131118 23535127820768 := by decide +kernel

theorem block1187 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    460717208305648870005 466339502655192542166 472183086855246510899 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([197592027853402236805, 15174328046867565752, 2299234818517187352, 231438119271127665, 11208891519941507, 23324362435870] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1188.1
    · exact block1189.1
    · exact block1190.1
    · exact block1191.1
    · exact block1192.1
    · exact block1193.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([197156616291067098410, 15488445086754320154, 2358746627049904443, 237858720809634344, 11489037569439015, 23429508131118] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1188.2.1
    · exact block1189.2.1
    · exact block1190.2.1
    · exact block1191.2.1
    · exact block1192.2.1
    · exact block1193.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([196774833464741812323, 15811216919260952472, 2419908817884483734, 244460959430305242, 11776270050014257, 23535127820768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1188.2.2
    · exact block1189.2.2
    · exact block1190.2.2
    · exact block1191.2.2
    · exact block1192.2.2
    · exact block1193.2.2


theorem block1194 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    40027203966075952621 40961191657219441968 41919114843946467381 := by decide +kernel

theorem block1195 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    3106807417277452395 3175795617344027583 3246383724550284838 := by decide +kernel

theorem block1196 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    110384806781870035 111846407464652192 113349786442575573 := by decide +kernel

theorem block1197 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    11258760865156671 10795726442272462 10353366014720551 := by decide +kernel

theorem block1198 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    5617233007978125 5238591045004155 4885472277511155 := by decide +kernel

theorem block1186 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    995172781525523928495 1012962249547142170446 1031282171586186625109 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([460717208305648870005, 40027203966075952621, 3106807417277452395, 110384806781870035, 11258760865156671, 5617233007978125] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1187.1
    · exact block1194.1
    · exact block1195.1
    · exact block1196.1
    · exact block1197.1
    · exact block1198.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([466339502655192542166, 40961191657219441968, 3175795617344027583, 111846407464652192, 10795726442272462, 5238591045004155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1187.2.1
    · exact block1194.2.1
    · exact block1195.2.1
    · exact block1196.2.1
    · exact block1197.2.1
    · exact block1198.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([472183086855246510899, 41919114843946467381, 3246383724550284838, 113349786442575573, 10353366014720551, 4885472277511155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1187.2.2
    · exact block1194.2.2
    · exact block1195.2.2
    · exact block1196.2.2
    · exact block1197.2.2
    · exact block1198.2.2


theorem block1199 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    58238578344142742033 59298166086676885720 60387587511489910266 := by decide +kernel

theorem block1200 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    3035229054267029717 2988509497598109668 2947127159421110002 := by decide +kernel

theorem block1201 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    610530679022769885 566556556806339380 526342245029875988 := by decide +kernel

theorem block1202 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    181514203355857851 162721573079156596 146066941408845535 := by decide +kernel

theorem block1203 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    34938999442705767 29363144509832901 24677130692285202 := by decide +kernel

theorem block1185 : Check 11 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    1763449365710089340929 1784766161332989745278 1807625536175180976153 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([995172781525523928495, 58238578344142742033, 3035229054267029717, 610530679022769885, 181514203355857851, 34938999442705767] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1186.1
    · exact block1199.1
    · exact block1200.1
    · exact block1201.1
    · exact block1202.1
    · exact block1203.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([1012962249547142170446, 59298166086676885720, 2988509497598109668, 566556556806339380, 162721573079156596, 29363144509832901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1186.2.1
    · exact block1199.2.1
    · exact block1200.2.1
    · exact block1201.2.1
    · exact block1202.2.1
    · exact block1203.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([1031282171586186625109, 60387587511489910266, 2947127159421110002, 526342245029875988, 146066941408845535, 24677130692285202] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1186.2.2
    · exact block1199.2.2
    · exact block1200.2.2
    · exact block1201.2.2
    · exact block1202.2.2
    · exact block1203.2.2


theorem block1204 : Check 11 4 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    106996758711873188655 103461482349355038816 100367594516440116405 := by decide +kernel

theorem block1205 : Check 11 3 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    18312598143863940205 16603104395766179064 15093803529842819515 := by decide +kernel

theorem block1206 : Check 11 2 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    4229368131465337070 3699159363125951077 3245816833022041968 := by decide +kernel

theorem block1207 : Check 11 1 (many cos30 30 12 5 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    727637959689841728 600539954382006970 497181199686371924 := by decide +kernel

theorem block1208 : Check 11 0 (many cos30 30 12 6 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    94234794569142949 70870903748286761 53299686395704178 := by decide +kernel

theorem block1130 : Check 12 6 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    80483296445794726281507 80741915421526885435610 81161612997255401719371 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 6 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([48811296964878476780947, 1763449365710089340929, 106996758711873188655, 18312598143863940205, 4229368131465337070, 727637959689841728, 94234794569142949] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1131.1
    · exact block1185.1
    · exact block1204.1
    · exact block1205.1
    · exact block1206.1
    · exact block1207.1
    · exact block1208.1
  · refine merge cos30 30 (charge 832 3 2) 11 6 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([49452898185015653563650, 1784766161332989745278, 103461482349355038816, 16603104395766179064, 3699159363125951077, 600539954382006970, 70870903748286761] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1131.2.1
    · exact block1185.2.1
    · exact block1204.2.1
    · exact block1205.2.1
    · exact block1206.2.1
    · exact block1207.2.1
    · exact block1208.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 6 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([50155176317197573349715, 1807625536175180976153, 100367594516440116405, 15093803529842819515, 3245816833022041968, 497181199686371924, 53299686395704178] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1131.2.2
    · exact block1185.2.2
    · exact block1204.2.2
    · exact block1205.2.2
    · exact block1206.2.2
    · exact block1207.2.2
    · exact block1208.2.2


theorem block1213 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    173120101703843165436 173060989137932636587 173045982336361319539 := by decide +kernel

theorem block1214 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    14303031159639064792 14589614416084100909 14883455042498642972 := by decide +kernel

theorem block1215 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    2059280693493487200 2108293146345183689 2158546706630718899 := by decide +kernel

theorem block1216 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    185762844286040096 190342071500191984 195036055625595922 := by decide +kernel

theorem block1217 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    7024093396138788 7168129618686192 7315167048298768 := by decide +kernel

theorem block1218 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))))
    19915485804119 19832888594742 19750633947886 := by decide +kernel

theorem block1212 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    413945233350093343884 419090309894526279061 424411130860774412771 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([173120101703843165436, 14303031159639064792, 2059280693493487200, 185762844286040096, 7024093396138788, 19915485804119] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1213.1
    · exact block1214.1
    · exact block1215.1
    · exact block1216.1
    · exact block1217.1
    · exact block1218.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([173060989137932636587, 14589614416084100909, 2108293146345183689, 190342071500191984, 7168129618686192, 19832888594742] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1213.2.1
    · exact block1214.2.1
    · exact block1215.2.1
    · exact block1216.2.1
    · exact block1217.2.1
    · exact block1218.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
      (fun i => ([173045982336361319539, 14883455042498642972, 2158546706630718899, 195036055625595922, 7315167048298768, 19750633947886] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1213.2.2
    · exact block1214.2.2
    · exact block1215.2.2
    · exact block1216.2.2
    · exact block1217.2.2
    · exact block1218.2.2


theorem block1219 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    34777914682766637488 35515422382115334427 36269967534360465519 := by decide +kernel

theorem block1220 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    2395458488362889814 2441234714014343049 2487955512772621448 := by decide +kernel

theorem block1221 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    82807407346313875 82738262779522961 82713798363744490 := by decide +kernel

theorem block1222 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    20139775873604747 19169968188486229 18251901638703168 := by decide +kernel

theorem block1223 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))))
    7895708893145543 7268776077565102 6691622801804428 := by decide +kernel

theorem block1211 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    866031157054449458460 880279181588176163755 894920414645137480217 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([413945233350093343884, 34777914682766637488, 2395458488362889814, 82807407346313875, 20139775873604747, 7895708893145543] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1212.1
    · exact block1219.1
    · exact block1220.1
    · exact block1221.1
    · exact block1222.1
    · exact block1223.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([419090309894526279061, 35515422382115334427, 2441234714014343049, 82738262779522961, 19169968188486229, 7268776077565102] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1212.2.1
    · exact block1219.2.1
    · exact block1220.2.1
    · exact block1221.2.1
    · exact block1222.2.1
    · exact block1223.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
      (fun i => ([424411130860774412771, 36269967534360465519, 2487955512772621448, 82713798363744490, 18251901638703168, 6691622801804428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1212.2.2
    · exact block1219.2.2
    · exact block1220.2.2
    · exact block1221.2.2
    · exact block1222.2.2
    · exact block1223.2.2


theorem block1224 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    47677944343216754674 48286946319993305154 48921924412754862175 := by decide +kernel

theorem block1225 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    3250495054309989503 3132051531951554280 3023402485827665329 := by decide +kernel

theorem block1226 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    888483483369989408 818364792683325488 754774055241056271 := by decide +kernel

theorem block1227 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    235842293937099429 209028380323527358 185541010027747274 := by decide +kernel

theorem block1228 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))))
    41834219436826328 34588261684670400 28597350744737526 := by decide +kernel

theorem block1210 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    1564115159865562134776 1571728984280629066975 1581216078651128599559 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([866031157054449458460, 47677944343216754674, 3250495054309989503, 888483483369989408, 235842293937099429, 41834219436826328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1211.1
    · exact block1224.1
    · exact block1225.1
    · exact block1226.1
    · exact block1227.1
    · exact block1228.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([880279181588176163755, 48286946319993305154, 3132051531951554280, 818364792683325488, 209028380323527358, 34588261684670400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1211.2.1
    · exact block1224.2.1
    · exact block1225.2.1
    · exact block1226.2.1
    · exact block1227.2.1
    · exact block1228.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
      (fun i => ([894920414645137480217, 48921924412754862175, 3023402485827665329, 754774055241056271, 185541010027747274, 28597350744737526] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1211.2.2
    · exact block1224.2.2
    · exact block1225.2.2
    · exact block1226.2.2
    · exact block1227.2.2
    · exact block1228.2.2


theorem block1229 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    118847260176746226256 112532471451078092658 106927693961634563617 := by decide +kernel

theorem block1230 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    24605111413308550448 22124460511263189171 19950952835150426256 := by decide +kernel

theorem block1231 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    5354531417960355893 4638437335853873562 4032525707984458146 := by decide +kernel

theorem block1232 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    863654430995287959 702745734781095783 573734163233536086 := by decide +kernel

theorem block1233 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    107006642292095293 78996540662576690 58318374476414369 := by decide +kernel

theorem block1209 : Check 12 5 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    4237671298635164972792 4011854654193937562075 3818898109354176084337 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([1564115159865562134776, 118847260176746226256, 24605111413308550448, 5354531417960355893, 863654430995287959, 107006642292095293] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1210.1
    · exact block1229.1
    · exact block1230.1
    · exact block1231.1
    · exact block1232.1
    · exact block1233.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([1571728984280629066975, 112532471451078092658, 22124460511263189171, 4638437335853873562, 702745734781095783, 78996540662576690] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1210.2.1
    · exact block1229.2.1
    · exact block1230.2.1
    · exact block1231.2.1
    · exact block1232.2.1
    · exact block1233.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([1581216078651128599559, 106927693961634563617, 19950952835150426256, 4032525707984458146, 573734163233536086, 58318374476414369] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1210.2.2
    · exact block1229.2.2
    · exact block1230.2.2
    · exact block1231.2.2
    · exact block1232.2.2
    · exact block1233.2.2


theorem block1235 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    143815360515839365553 133706707745851561111 124728961605890512591 := by decide +kernel

theorem block1236 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    32810894209225188079 29286821708948609759 26223800078186963634 := by decide +kernel

theorem block1237 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    6677839483777317735 5726350518285830204 4929908849189394161 := by decide +kernel

theorem block1238 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    1015570517583465636 814358843710596436 655365223427716193 := by decide +kernel

theorem block1239 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start))))
    120818440026739349 87528829751311198 63411645076185673 := by decide +kernel

theorem block1234 : Check 12 4 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    601002013403395225761 532893638131060429199 474823448082837570471 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([143815360515839365553, 32810894209225188079, 6677839483777317735, 1015570517583465636, 120818440026739349] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1235.1
    · exact block1236.1
    · exact block1237.1
    · exact block1238.1
    · exact block1239.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([133706707745851561111, 29286821708948609759, 5726350518285830204, 814358843710596436, 87528829751311198] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1235.2.1
    · exact block1236.2.1
    · exact block1237.2.1
    · exact block1238.2.1
    · exact block1239.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 0 start)))
      (fun i => ([124728961605890512591, 26223800078186963634, 4929908849189394161, 655365223427716193, 63411645076185673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1235.2.2
    · exact block1236.2.2
    · exact block1237.2.2
    · exact block1238.2.2
    · exact block1239.2.2


theorem block1240 : Check 12 3 (many cos30 30 13 4 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    107787118810285239331 92100188014690495069 79130903719506248005 := by decide +kernel

theorem block1241 : Check 12 2 (many cos30 30 13 5 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    16076329948964268426 13066493190096863979 10688706377668064772 := by decide +kernel

theorem block1242 : Check 12 1 (many cos30 30 13 6 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    1912732815637776839 1436789044002726100 1085150674147058089 := by decide +kernel

theorem block1243 : Check 12 0 (many cos30 30 13 7 (many cos30 30 14 1 (many cos30 30 15 0 start)))
    187078760267369948 125384315254075792 84035336182819150 := by decide +kernel

theorem block907 : Check 13 7 (many cos30 30 14 1 (many cos30 30 15 0 start))
    6684874019248668887399130 7116997893820430300540563 7693648212958112812918850 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 7 (many cos30 30 14 1 (many cos30 30 15 0 start))
      (fun i => ([4961817985527054528745576, 80483296445794726281507, 4237671298635164972792, 601002013403395225761, 107787118810285239331, 16076329948964268426, 1912732815637776839, 187078760267369948] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block908.1
    · exact block1130.1
    · exact block1209.1
    · exact block1234.1
    · exact block1240.1
    · exact block1241.1
    · exact block1242.1
    · exact block1243.1
  · refine merge cos30 30 (charge 832 3 2) 12 7 (many cos30 30 14 1 (many cos30 30 15 0 start))
      (fun i => ([5439388548894028716225299, 80741915421526885435610, 4011854654193937562075, 532893638131060429199, 92100188014690495069, 13066493190096863979, 1436789044002726100, 125384315254075792] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block908.2.1
    · exact block1130.2.1
    · exact block1209.2.1
    · exact block1234.2.1
    · exact block1240.2.1
    · exact block1241.2.1
    · exact block1242.2.1
    · exact block1243.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 7 (many cos30 30 14 1 (many cos30 30 15 0 start))
      (fun i => ([6051654603553826156746812, 81161612997255401719371, 3818898109354176084337, 474823448082837570471, 79130903719506248005, 10688706377668064772, 1085150674147058089, 84035336182819150] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block908.2.2
    · exact block1130.2.2
    · exact block1209.2.2
    · exact block1234.2.2
    · exact block1240.2.2
    · exact block1241.2.2
    · exact block1242.2.2
    · exact block1243.2.2


theorem block1251 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    5542915032417676491701 5868850008491783770623 6225570164772701736822 := by decide +kernel

theorem block1252 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    161763233595617529725 159655713429151393879 157656606688786714067 := by decide +kernel

theorem block1253 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    14849430118402434771 14515988491422715546 14190186375300895802 := by decide +kernel

theorem block1254 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    997676975458722473 977323479841020527 957390856124674955 := by decide +kernel

theorem block1255 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    31576685115907182 31113382751938646 30657252647126859 := by decide +kernel

theorem block1256 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    584135611811004 589694461167671 595323232648277 := by decide +kernel

theorem block1257 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))))
    402333156453133 409919548272962 417648989055873 := by decide +kernel

theorem block1250 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    8542384266529926967301 8819656303949625651691 9129541936767422537762 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
      (fun i => ([5542915032417676491701, 161763233595617529725, 14849430118402434771, 997676975458722473, 31576685115907182, 584135611811004, 402333156453133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1251.1
    · exact block1252.1
    · exact block1253.1
    · exact block1254.1
    · exact block1255.1
    · exact block1256.1
    · exact block1257.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
      (fun i => ([5868850008491783770623, 159655713429151393879, 14515988491422715546, 977323479841020527, 31113382751938646, 589694461167671, 409919548272962] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1251.2.1
    · exact block1252.2.1
    · exact block1253.2.1
    · exact block1254.2.1
    · exact block1255.2.1
    · exact block1256.2.1
    · exact block1257.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
      (fun i => ([6225570164772701736822, 157656606688786714067, 14190186375300895802, 957390856124674955, 30657252647126859, 595323232648277, 417648989055873] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1251.2.2
    · exact block1252.2.2
    · exact block1253.2.2
    · exact block1254.2.2
    · exact block1255.2.2
    · exact block1256.2.2
    · exact block1257.2.2


theorem block1258 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    298721862361936188690 293304605008818138558 288022673346192570902 := by decide +kernel

theorem block1259 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    13925412788563480166 13694255616189334893 13467341725003770029 := by decide +kernel

theorem block1260 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    415972933203711941 416159586879211202 416455477788297307 := by decide +kernel

theorem block1261 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    66869221675522858 68517869925032766 70212123665037295 := by decide +kernel

theorem block1262 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    15891247855321651 16421099625681680 16969441162126452 := by decide +kernel

theorem block1263 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))))
    2195827171915868 2293770133446370 2396081755605566 := by decide +kernel

theorem block1249 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    13048367317228913810565 13247296376126156514367 13480749788483183145254 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
      (fun i => ([8542384266529926967301, 298721862361936188690, 13925412788563480166, 415972933203711941, 66869221675522858, 15891247855321651, 2195827171915868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1250.1
    · exact block1258.1
    · exact block1259.1
    · exact block1260.1
    · exact block1261.1
    · exact block1262.1
    · exact block1263.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
      (fun i => ([8819656303949625651691, 293304605008818138558, 13694255616189334893, 416159586879211202, 68517869925032766, 16421099625681680, 2293770133446370] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1250.2.1
    · exact block1258.2.1
    · exact block1259.2.1
    · exact block1260.2.1
    · exact block1261.2.1
    · exact block1262.2.1
    · exact block1263.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
      (fun i => ([9129541936767422537762, 288022673346192570902, 13467341725003770029, 416455477788297307, 70212123665037295, 16969441162126452, 2396081755605566] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1250.2.2
    · exact block1258.2.2
    · exact block1259.2.2
    · exact block1260.2.2
    · exact block1261.2.2
    · exact block1262.2.2
    · exact block1263.2.2


theorem block1264 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    357661051313752973790 352947761902750412179 348354430835630331742 := by decide +kernel

theorem block1265 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    14682587853513128000 14831665448397084883 14987997519211460751 := by decide +kernel

theorem block1266 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    1990341447724443211 2046859589920308186 2105160818941894800 := by decide +kernel

theorem block1267 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    287225861190323321 296684646493928640 306468914014691491 := by decide +kernel

theorem block1268 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    23992634225799276 24852372314651553 25743046834731802 := by decide +kernel

theorem block1269 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    891602242362448 916743981493183 942594676946014 := by decide +kernel

theorem block1248 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    18613307690841190344509 18776101622508007398743 18975664071109256947938 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([13048367317228913810565, 357661051313752973790, 14682587853513128000, 1990341447724443211, 287225861190323321, 23992634225799276, 891602242362448] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1249.1
    · exact block1264.1
    · exact block1265.1
    · exact block1266.1
    · exact block1267.1
    · exact block1268.1
    · exact block1269.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([13247296376126156514367, 352947761902750412179, 14831665448397084883, 2046859589920308186, 296684646493928640, 24852372314651553, 916743981493183] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1249.2.1
    · exact block1264.2.1
    · exact block1265.2.1
    · exact block1266.2.1
    · exact block1267.2.1
    · exact block1268.2.1
    · exact block1269.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([13480749788483183145254, 348354430835630331742, 14987997519211460751, 2105160818941894800, 306468914014691491, 25743046834731802, 942594676946014] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1249.2.2
    · exact block1264.2.2
    · exact block1265.2.2
    · exact block1266.2.2
    · exact block1267.2.2
    · exact block1268.2.2
    · exact block1269.2.2


theorem block1271 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    274832787670737379040 272402641372674067227 270052911825408366135 := by decide +kernel

theorem block1272 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    14743869727769170302 14996815521867906063 15258215523828858135 := by decide +kernel

theorem block1273 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    2267925318910689866 2331565664648188205 2397153437733239958 := by decide +kernel

theorem block1274 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    282527703945786579 291460576728052456 300684990506181390 := by decide +kernel

theorem block1275 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    19438135372197221 20064189355079253 20710489059667116 := by decide +kernel

theorem block1276 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    431338414545323 439762590099696 448351292464986 := by decide +kernel

theorem block1270 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    537159567679560831036 540569476866814383049 544247190179653305837 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([274832787670737379040, 14743869727769170302, 2267925318910689866, 282527703945786579, 19438135372197221, 431338414545323] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1271.1
    · exact block1272.1
    · exact block1273.1
    · exact block1274.1
    · exact block1275.1
    · exact block1276.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([272402641372674067227, 14996815521867906063, 2331565664648188205, 291460576728052456, 20064189355079253, 439762590099696] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1271.2.1
    · exact block1272.2.1
    · exact block1273.2.1
    · exact block1274.2.1
    · exact block1275.2.1
    · exact block1276.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([270052911825408366135, 15258215523828858135, 2397153437733239958, 300684990506181390, 20710489059667116, 448351292464986] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1271.2.2
    · exact block1272.2.2
    · exact block1273.2.2
    · exact block1274.2.2
    · exact block1275.2.2
    · exact block1276.2.2


theorem block1277 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    42391654191148309655 43464261268120533535 44568373114287691802 := by decide +kernel

theorem block1278 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    4010437702013101489 4115817262938751309 4224090307620498718 := by decide +kernel

theorem block1279 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    198353563737888117 202967723485967167 207692812469465209 := by decide +kernel

theorem block1280 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    4099002875068742 4049575700220998 4002125571232416 := by decide +kernel

theorem block1281 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    2352545990280281 2248650300165871 2149342964314861 := by decide +kernel

theorem block1247 : Check 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    28292934213579399419009 28578955468857497384311 28907339430393702346118 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([18613307690841190344509, 537159567679560831036, 42391654191148309655, 4010437702013101489, 198353563737888117, 4099002875068742, 2352545990280281] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1248.1
    · exact block1270.1
    · exact block1277.1
    · exact block1278.1
    · exact block1279.1
    · exact block1280.1
    · exact block1281.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([18776101622508007398743, 540569476866814383049, 43464261268120533535, 4115817262938751309, 202967723485967167, 4049575700220998, 2248650300165871] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1248.2.1
    · exact block1270.2.1
    · exact block1277.2.1
    · exact block1278.2.1
    · exact block1279.2.1
    · exact block1280.2.1
    · exact block1281.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([18975664071109256947938, 544247190179653305837, 44568373114287691802, 4224090307620498718, 207692812469465209, 4002125571232416, 2149342964314861] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1248.2.2
    · exact block1270.2.2
    · exact block1277.2.2
    · exact block1278.2.2
    · exact block1279.2.2
    · exact block1280.2.2
    · exact block1281.2.2


theorem block1284 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    218152307918061588045 217179951717111625695 216267116758602488167 := by decide +kernel

theorem block1285 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    14927239629490170313 15225378059997611122 15532127054667458042 := by decide +kernel

theorem block1286 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    2301557751208645450 2362752305719667492 2425699299261498796 := by decide +kernel

theorem block1287 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    248469431917865270 255670883360100798 263085868954675057 := by decide +kernel

theorem block1288 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    13618845720587583 13989725149472510 14370792888136611 := by decide +kernel

theorem block1289 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    98706561809457 99624108936460 100550185311314 := by decide +kernel

theorem block1283 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    480457235082363240039 485519861198126267955 490816109829091915915 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([218152307918061588045, 14927239629490170313, 2301557751208645450, 248469431917865270, 13618845720587583, 98706561809457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1284.1
    · exact block1285.1
    · exact block1286.1
    · exact block1287.1
    · exact block1288.1
    · exact block1289.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([217179951717111625695, 15225378059997611122, 2362752305719667492, 255670883360100798, 13989725149472510, 99624108936460] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1284.2.1
    · exact block1285.2.1
    · exact block1286.2.1
    · exact block1287.2.1
    · exact block1288.2.1
    · exact block1289.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([216267116758602488167, 15532127054667458042, 2425699299261498796, 263085868954675057, 14370792888136611, 100550185311314] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1284.2.2
    · exact block1285.2.2
    · exact block1286.2.2
    · exact block1287.2.2
    · exact block1288.2.2
    · exact block1289.2.2


theorem block1290 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    40840766929274213587 41821356593226778602 42828151213547535201 := by decide +kernel

theorem block1291 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    3389025529102405285 3468541527215936345 3550001064482888331 := by decide +kernel

theorem block1292 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    131822023380554012 134128618615558434 136488092441776396 := by decide +kernel

theorem block1293 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    7749105316910284 7471794331316195 7205379257810139 := by decide +kernel

theorem block1294 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    4437780866314741 4170862947689722 3919999263698933 := by decide +kernel

theorem block1282 : Check 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    1035733624822720802701 1053936588869107549199 1072718582256288089821 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([480457235082363240039, 40840766929274213587, 3389025529102405285, 131822023380554012, 7749105316910284, 4437780866314741] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1283.1
    · exact block1290.1
    · exact block1291.1
    · exact block1292.1
    · exact block1293.1
    · exact block1294.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([485519861198126267955, 41821356593226778602, 3468541527215936345, 134128618615558434, 7471794331316195, 4170862947689722] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1283.2.1
    · exact block1290.2.1
    · exact block1291.2.1
    · exact block1292.2.1
    · exact block1293.2.1
    · exact block1294.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([490816109829091915915, 42828151213547535201, 3550001064482888331, 136488092441776396, 7205379257810139, 3919999263698933] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1283.2.2
    · exact block1290.2.2
    · exact block1291.2.2
    · exact block1292.2.2
    · exact block1293.2.2
    · exact block1294.2.2


theorem block1295 : Check 10 4 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    62022155719932387165 63264417029538465995 64539232153277362452 := by decide +kernel

theorem block1296 : Check 10 3 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    3030250034010368770 3015207253135495129 3003921828963702709 := by decide +kernel

theorem block1297 : Check 10 2 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    480791176919932402 448499722422326632 418815932015018873 := by decide +kernel

theorem block1298 : Check 10 1 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    152325467703201326 137506301524539021 124277611721886562 := by decide +kernel

theorem block1299 : Check 10 0 (many cos30 30 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    30943362832189623 26272294654539729 22306349512113268 := by decide +kernel

theorem block1246 : Check 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    45074523807570709851465 45640215287692735581407 46258748570802975603106 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([28292934213579399419009, 1035733624822720802701, 62022155719932387165, 3030250034010368770, 480791176919932402, 152325467703201326, 30943362832189623] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1247.1
    · exact block1282.1
    · exact block1295.1
    · exact block1296.1
    · exact block1297.1
    · exact block1298.1
    · exact block1299.1
  · refine merge cos30 30 (charge 832 3 2) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([28578955468857497384311, 1053936588869107549199, 63264417029538465995, 3015207253135495129, 448499722422326632, 137506301524539021, 26272294654539729] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1247.2.1
    · exact block1282.2.1
    · exact block1295.2.1
    · exact block1296.2.1
    · exact block1297.2.1
    · exact block1298.2.1
    · exact block1299.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([28907339430393702346118, 1072718582256288089821, 64539232153277362452, 3003921828963702709, 418815932015018873, 124277611721886562, 22306349512113268] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1247.2.2
    · exact block1282.2.2
    · exact block1295.2.2
    · exact block1296.2.2
    · exact block1297.2.2
    · exact block1298.2.2
    · exact block1299.2.2


theorem block1303 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    182050045362103086950 181821629586145242527 181640209123257266464 := by decide +kernel

theorem block1304 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    14455242447157584668 14746263536066820868 15044868200270077977 := by decide +kernel

theorem block1305 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    2121178387512368747 2173030334392315457 2226234411828392609 := by decide +kernel

theorem block1306 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    199838389416930476 204961752401086535 210218791884262451 := by decide +kernel

theorem block1307 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    8327407108633864 8510473706217781 8697626413873495 := by decide +kernel

theorem block1308 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    1358628554506 1357154735860 1355682515990 := by decide +kernel

theorem block1302 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    428102912532332574902 433283299840041962287 438651624444785137954 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([182050045362103086950, 14455242447157584668, 2121178387512368747, 199838389416930476, 8327407108633864, 1358628554506] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1303.1
    · exact block1304.1
    · exact block1305.1
    · exact block1306.1
    · exact block1307.1
    · exact block1308.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([181821629586145242527, 14746263536066820868, 2173030334392315457, 204961752401086535, 8510473706217781, 1357154735860] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1303.2.1
    · exact block1304.2.1
    · exact block1305.2.1
    · exact block1306.2.1
    · exact block1307.2.1
    · exact block1308.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([181640209123257266464, 15044868200270077977, 2226234411828392609, 210218791884262451, 8697626413873495, 1355682515990] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1303.2.2
    · exact block1304.2.2
    · exact block1305.2.2
    · exact block1306.2.2
    · exact block1307.2.2
    · exact block1308.2.2


theorem block1309 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    36200710673866757319 36991674767019878637 37801536853929297836 := by decide +kernel

theorem block1310 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    2606278119196708538 2658751650959430396 2712345268166951527 := by decide +kernel

theorem block1311 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    88787153230518582 89233619500543842 89718668599519597 := by decide +kernel

theorem block1312 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    16533338183784499 15778080506710649 15060788830386864 := by decide +kernel

theorem block1313 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    7027232795423963 6499605781878066 6011594684515371 := by decide +kernel

theorem block1301 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    903011654801466302908 918159036934218421889 933735531335053186146 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([428102912532332574902, 36200710673866757319, 2606278119196708538, 88787153230518582, 16533338183784499, 7027232795423963] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1302.1
    · exact block1309.1
    · exact block1310.1
    · exact block1311.1
    · exact block1312.1
    · exact block1313.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([433283299840041962287, 36991674767019878637, 2658751650959430396, 89233619500543842, 15778080506710649, 6499605781878066] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1302.2.1
    · exact block1309.2.1
    · exact block1310.2.1
    · exact block1311.2.1
    · exact block1312.2.1
    · exact block1313.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([438651624444785137954, 37801536853929297836, 2712345268166951527, 89718668599519597, 15060788830386864, 6011594684515371] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1302.2.2
    · exact block1309.2.2
    · exact block1310.2.2
    · exact block1311.2.2
    · exact block1312.2.2
    · exact block1313.2.2


theorem block1314 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    50504486248528826245 51252622488648583544 52026730524176075510 := by decide +kernel

theorem block1315 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    3087714289850762402 2997022199193578125 2914181624627536605 := by decide +kernel

theorem block1316 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    779720134071907606 720099388930534446 665862482176627744 := by decide +kernel

theorem block1317 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    215290219183882876 191614933997569602 170787678826311619 := by decide +kernel

theorem block1318 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    39246052336131331 32642364577267479 27149838054266848 := by decide +kernel

theorem block1300 : Check 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    1612421790816004502590 1624547851289168265497 1638370909259887093622 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([903011654801466302908, 50504486248528826245, 3087714289850762402, 779720134071907606, 215290219183882876, 39246052336131331] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1301.1
    · exact block1314.1
    · exact block1315.1
    · exact block1316.1
    · exact block1317.1
    · exact block1318.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([918159036934218421889, 51252622488648583544, 2997022199193578125, 720099388930534446, 191614933997569602, 32642364577267479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1301.2.1
    · exact block1314.2.1
    · exact block1315.2.1
    · exact block1316.2.1
    · exact block1317.2.1
    · exact block1318.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([933735531335053186146, 52026730524176075510, 2914181624627536605, 665862482176627744, 170787678826311619, 27149838054266848] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1301.2.2
    · exact block1314.2.2
    · exact block1315.2.2
    · exact block1316.2.2
    · exact block1317.2.2
    · exact block1318.2.2


theorem block1319 : Check 11 4 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    112574160082517645199 107332935861757056356 102690317972326273880 := by decide +kernel

theorem block1320 : Check 11 3 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    22151934639305302469 19975254585787564038 18062574376833261502 := by decide +kernel

theorem block1321 : Check 11 2 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    4929475725981128634 4285566098733899170 3738619141931067353 := by decide +kernel

theorem block1322 : Check 11 1 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    812647274116749016 664702090400949128 545463720865961137 := by decide +kernel

theorem block1323 : Check 11 0 (many cos30 30 12 6 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    102226986601694353 75983315607802099 56476909304290989 := by decide +kernel

theorem block1245 : Check 12 6 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    76067989422611066111349 75931827985846205762523 75976242611219714326010 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 6 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([45074523807570709851465, 1612421790816004502590, 112574160082517645199, 22151934639305302469, 4929475725981128634, 812647274116749016, 102226986601694353] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1246.1
    · exact block1300.1
    · exact block1319.1
    · exact block1320.1
    · exact block1321.1
    · exact block1322.1
    · exact block1323.1
  · refine merge cos30 30 (charge 832 3 2) 11 6 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([45640215287692735581407, 1624547851289168265497, 107332935861757056356, 19975254585787564038, 4285566098733899170, 664702090400949128, 75983315607802099] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1246.2.1
    · exact block1300.2.1
    · exact block1319.2.1
    · exact block1320.2.1
    · exact block1321.2.1
    · exact block1322.2.1
    · exact block1323.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 6 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([46258748570802975603106, 1638370909259887093622, 102690317972326273880, 18062574376833261502, 3738619141931067353, 545463720865961137, 56476909304290989] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1246.2.2
    · exact block1300.2.2
    · exact block1319.2.2
    · exact block1320.2.2
    · exact block1321.2.2
    · exact block1322.2.2
    · exact block1323.2.2


theorem block1328 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    159602587324529910433 159658715421284055386 159753076027289079765 := by decide +kernel

theorem block1329 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    13415922431889818142 13673545060798303921 13937305217716438470 := by decide +kernel

theorem block1330 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    1854244255222775348 1895473687496558021 1937674480521856096 := by decide +kernel

theorem block1331 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    154513907575682459 157979890169810743 161524828269348821 := by decide +kernel

theorem block1332 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    4752354815651812 4835341885948894 4919800590104454 := by decide +kernel

theorem block1333 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))))
    116538897759489 115373120257099 114219004416276 := by decide +kernel

theorem block1327 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    380676612088374151101 385242024033438413564 389952332742225291137 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([159602587324529910433, 13415922431889818142, 1854244255222775348, 154513907575682459, 4752354815651812, 116538897759489] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1328.1
    · exact block1329.1
    · exact block1330.1
    · exact block1331.1
    · exact block1332.1
    · exact block1333.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([159658715421284055386, 13673545060798303921, 1895473687496558021, 157979890169810743, 4835341885948894, 115373120257099] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1328.2.1
    · exact block1329.2.1
    · exact block1330.2.1
    · exact block1331.2.1
    · exact block1332.2.1
    · exact block1333.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
      (fun i => ([159753076027289079765, 13937305217716438470, 1937674480521856096, 161524828269348821, 4919800590104454, 114219004416276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1328.2.2
    · exact block1329.2.2
    · exact block1330.2.2
    · exact block1331.2.2
    · exact block1332.2.2
    · exact block1333.2.2


theorem block1334 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    30675191181340063415 31277156434315541569 31891976991166812762 := by decide +kernel

theorem block1335 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    1942990711133447125 1975314308878602566 2008272883064514446 := by decide +kernel

theorem block1336 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    78547416061068806 77391659538710937 76306949095500309 := by decide +kernel

theorem block1337 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    28164717515768040 26680833749600570 25284258673496399 := by decide +kernel

theorem block1338 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))))
    9613164002225243 8774520538471192 8009039548501483 := by decide +kernel

theorem block1326 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    773992744281330825707 785632744852033930598 797586603863545780693 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([380676612088374151101, 30675191181340063415, 1942990711133447125, 78547416061068806, 28164717515768040, 9613164002225243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1327.1
    · exact block1334.1
    · exact block1335.1
    · exact block1336.1
    · exact block1337.1
    · exact block1338.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([385242024033438413564, 31277156434315541569, 1975314308878602566, 77391659538710937, 26680833749600570, 8774520538471192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1327.2.1
    · exact block1334.2.1
    · exact block1335.2.1
    · exact block1336.2.1
    · exact block1337.2.1
    · exact block1338.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
      (fun i => ([389952332742225291137, 31891976991166812762, 2008272883064514446, 76306949095500309, 25284258673496399, 8009039548501483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1327.2.2
    · exact block1334.2.2
    · exact block1335.2.2
    · exact block1336.2.2
    · exact block1337.2.2
    · exact block1338.2.2


theorem block1339 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    41356113092143190898 41660315302624864108 41992217912288467007 := by decide +kernel

theorem block1340 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    3699242201738059239 3519019864489859008 3353308271314014810 := by decide +kernel

theorem block1341 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    1116305661610046597 1023443293910827083 939684522303823927 := by decide +kernel

theorem block1342 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    275762719584121165 242563492039616808 213705539027950842 := by decide +kernel

theorem block1343 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))))
    46645201368085309 38159142211604983 31216933181078987 := by decide +kernel

theorem block1325 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    1448381680211597255095 1445498327884683802734 1444911260607327552267 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([773992744281330825707, 41356113092143190898, 3699242201738059239, 1116305661610046597, 275762719584121165, 46645201368085309] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1326.1
    · exact block1339.1
    · exact block1340.1
    · exact block1341.1
    · exact block1342.1
    · exact block1343.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([785632744852033930598, 41660315302624864108, 3519019864489859008, 1023443293910827083, 242563492039616808, 38159142211604983] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1326.2.1
    · exact block1339.2.1
    · exact block1340.2.1
    · exact block1341.2.1
    · exact block1342.2.1
    · exact block1343.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
      (fun i => ([797586603863545780693, 41992217912288467007, 3353308271314014810, 939684522303823927, 213705539027950842, 31216933181078987] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1326.2.2
    · exact block1339.2.2
    · exact block1340.2.2
    · exact block1341.2.2
    · exact block1342.2.2
    · exact block1343.2.2


theorem block1344 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    132729054953378918562 124106040037390460457 116441501785754413607 := by decide +kernel

theorem block1345 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    29650046285406881491 26535799705301803919 23820837863954630911 := by decide +kernel

theorem block1346 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    6179172688705945319 5318785727451109250 4595714824951216077 := by decide +kernel

theorem block1347 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    958641489876338487 772851760050968151 625255739740858603 := by decide +kernel

theorem block1348 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    115650709017410012 84366010349171221 61544142381046546 := by decide +kernel

theorem block1324 : Check 12 5 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    4536400038136801525219 4238021427802000235216 3981806850754616388649 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([1448381680211597255095, 132729054953378918562, 29650046285406881491, 6179172688705945319, 958641489876338487, 115650709017410012] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1325.1
    · exact block1344.1
    · exact block1345.1
    · exact block1346.1
    · exact block1347.1
    · exact block1348.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([1445498327884683802734, 124106040037390460457, 26535799705301803919, 5318785727451109250, 772851760050968151, 84366010349171221] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1325.2.1
    · exact block1344.2.1
    · exact block1345.2.1
    · exact block1346.2.1
    · exact block1347.2.1
    · exact block1348.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([1444911260607327552267, 116441501785754413607, 23820837863954630911, 4595714824951216077, 625255739740858603, 61544142381046546] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1325.2.2
    · exact block1344.2.2
    · exact block1345.2.2
    · exact block1346.2.2
    · exact block1347.2.2
    · exact block1348.2.2


theorem block1350 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    167887122720223999620 154604606495208534329 142832067046868312936 := by decide +kernel

theorem block1351 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    39225950427933394960 34855534128700109818 31076656287672968237 := by decide +kernel

theorem block1352 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    7637734614762762422 6505684541792561893 5564734931138084204 := by decide +kernel

theorem block1353 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    1121064485596756528 890445540909993201 709925444738085186 := by decide +kernel

theorem block1354 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start))))
    130134053210414920 93145181225278905 66669903622088120 := by decide +kernel

theorem block1349 : Check 12 4 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    702956565288460305044 619569888736555143217 548783288385138215600 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([167887122720223999620, 39225950427933394960, 7637734614762762422, 1121064485596756528, 130134053210414920] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1350.1
    · exact block1351.1
    · exact block1352.1
    · exact block1353.1
    · exact block1354.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([154604606495208534329, 34855534128700109818, 6505684541792561893, 890445540909993201, 93145181225278905] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1350.2.1
    · exact block1351.2.1
    · exact block1352.2.1
    · exact block1353.2.1
    · exact block1354.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 0 start)))
      (fun i => ([142832067046868312936, 31076656287672968237, 5564734931138084204, 709925444738085186, 66669903622088120] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1350.2.2
    · exact block1351.2.2
    · exact block1352.2.2
    · exact block1353.2.2
    · exact block1354.2.2


theorem block1355 : Check 12 3 (many cos30 30 13 3 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    123860245804399543449 105274937218515031264 90001659590901232328 := by decide +kernel

theorem block1356 : Check 12 2 (many cos30 30 13 4 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    17894735305281441273 14433797145124421816 11720972967838033310 := by decide +kernel

theorem block1357 : Check 12 1 (many cos30 30 13 5 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    2075729880950051991 1543315651465581611 1153925304726819774 := by decide +kernel

theorem block1358 : Check 12 0 (many cos30 30 13 6 (many cos30 30 14 2 (many cos30 30 15 0 start)))
    199262269597883464 131871486673451642 87272362362227401 := by decide +kernel

theorem block1244 : Check 13 6 (many cos30 30 14 2 (many cos30 30 15 0 start))
    197205852521928450097945 184575136093684275990615 174125360259907461042950 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 6 (many cos30 30 14 2 (many cos30 30 15 0 start))
      (fun i => ([76067989422611066111349, 4536400038136801525219, 702956565288460305044, 123860245804399543449, 17894735305281441273, 2075729880950051991, 199262269597883464] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1245.1
    · exact block1324.1
    · exact block1349.1
    · exact block1355.1
    · exact block1356.1
    · exact block1357.1
    · exact block1358.1
  · refine merge cos30 30 (charge 832 3 2) 12 6 (many cos30 30 14 2 (many cos30 30 15 0 start))
      (fun i => ([75931827985846205762523, 4238021427802000235216, 619569888736555143217, 105274937218515031264, 14433797145124421816, 1543315651465581611, 131871486673451642] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1245.2.1
    · exact block1324.2.1
    · exact block1349.2.1
    · exact block1355.2.1
    · exact block1356.2.1
    · exact block1357.2.1
    · exact block1358.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 6 (many cos30 30 14 2 (many cos30 30 15 0 start))
      (fun i => ([75976242611219714326010, 3981806850754616388649, 548783288385138215600, 90001659590901232328, 11720972967838033310, 1153925304726819774, 87272362362227401] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1245.2.2
    · exact block1324.2.2
    · exact block1349.2.2
    · exact block1355.2.2
    · exact block1356.2.2
    · exact block1357.2.2
    · exact block1358.2.2


theorem block1364 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))))
    147002542158242751652 147126940536687895320 147284081749511210869 := by decide +kernel

theorem block1365 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))))
    12419101929819085447 12645483303262561251 12876912334751531841 := by decide +kernel

theorem block1366 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))))
    1637594543488436557 1671317007048749385 1705772477827693879 := by decide +kernel

theorem block1367 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))))
    124556652205072304 127067731032075361 129630195536001126 := by decide +kernel

theorem block1368 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))))
    2998200050698235 3040087099783174 3082588031183501 := by decide +kernel

theorem block1369 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))))
    300576778200972 295762597252539 291025522520836 := by decide +kernel

theorem block1363 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
    346911349833335142626 350852543704924247278 354910439712229721351 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
      (fun i => ([147002542158242751652, 12419101929819085447, 1637594543488436557, 124556652205072304, 2998200050698235, 300576778200972] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1364.1
    · exact block1365.1
    · exact block1366.1
    · exact block1367.1
    · exact block1368.1
    · exact block1369.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
      (fun i => ([147126940536687895320, 12645483303262561251, 1671317007048749385, 127067731032075361, 3040087099783174, 295762597252539] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1364.2.1
    · exact block1365.2.1
    · exact block1366.2.1
    · exact block1367.2.1
    · exact block1368.2.1
    · exact block1369.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
      (fun i => ([147284081749511210869, 12876912334751531841, 1705772477827693879, 129630195536001126, 3082588031183501, 291025522520836] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1364.2.2
    · exact block1365.2.2
    · exact block1366.2.2
    · exact block1367.2.2
    · exact block1368.2.2
    · exact block1369.2.2


theorem block1370 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
    26520380231850993795 26997061798181467276 27483105979131995526 := by decide +kernel

theorem block1371 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
    1544300221409564576 1565147200264327280 1586432445948712346 := by decide +kernel

theorem block1372 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
    87941776773059941 85439380998595839 83062879859908894 := by decide +kernel

theorem block1373 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
    38156761364205657 35962167690434767 33908772798082078 := by decide +kernel

theorem block1374 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))))
    11539816064701380 10441614385310635 9447924504188995 := by decide +kernel

theorem block1362 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
    684344318173279355616 693475305252764400038 702858863138271496051 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
      (fun i => ([346911349833335142626, 26520380231850993795, 1544300221409564576, 87941776773059941, 38156761364205657, 11539816064701380] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1363.1
    · exact block1370.1
    · exact block1371.1
    · exact block1372.1
    · exact block1373.1
    · exact block1374.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
      (fun i => ([350852543704924247278, 26997061798181467276, 1565147200264327280, 85439380998595839, 35962167690434767, 10441614385310635] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1363.2.1
    · exact block1370.2.1
    · exact block1371.2.1
    · exact block1372.2.1
    · exact block1373.2.1
    · exact block1374.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
      (fun i => ([354910439712229721351, 27483105979131995526, 1586432445948712346, 83062879859908894, 33908772798082078, 9447924504188995] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1363.2.2
    · exact block1370.2.2
    · exact block1371.2.2
    · exact block1372.2.2
    · exact block1373.2.2
    · exact block1374.2.2


theorem block1375 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
    36414389864027334879 36406297119452764295 36432463339427375836 := by decide +kernel

theorem block1376 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
    4454929297056558564 4195619865091112808 3957571792266330807 := by decide +kernel

theorem block1377 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
    1385824726227847415 1264483184151772041 1155644734794797456 := by decide +kernel

theorem block1378 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
    319850945984035032 279155794765134213 244059250658803284 := by decide +kernel

theorem block1379 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))))
    51787456829078149 41913294062240207 33921808999924413 := by decide +kernel

theorem block1361 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    1364796641091296143494 1350195414774280742252 1338548184947484127107 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
      (fun i => ([684344318173279355616, 36414389864027334879, 4454929297056558564, 1385824726227847415, 319850945984035032, 51787456829078149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1362.1
    · exact block1375.1
    · exact block1376.1
    · exact block1377.1
    · exact block1378.1
    · exact block1379.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
      (fun i => ([693475305252764400038, 36406297119452764295, 4195619865091112808, 1264483184151772041, 279155794765134213, 41913294062240207] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1362.2.1
    · exact block1375.2.1
    · exact block1376.2.1
    · exact block1377.2.1
    · exact block1378.2.1
    · exact block1379.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
      (fun i => ([702858863138271496051, 36432463339427375836, 3957571792266330807, 1155644734794797456, 244059250658803284, 33921808999924413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1362.2.2
    · exact block1375.2.2
    · exact block1376.2.2
    · exact block1377.2.2
    · exact block1378.2.2
    · exact block1379.2.2


theorem block1380 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    153067797719208111205 141618130055690257306 131453766650006303640 := by decide +kernel

theorem block1381 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    35558565321795162019 31680295524055972628 28316644896162745135 := by decide +kernel

theorem block1382 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    7088830241693966313 6061709404383521278 5204483477427067305 := by decide +kernel

theorem block1383 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    1060222373280044301 846737256341362926 678717058255369807 := by decide +kernel

theorem block1384 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    124715712316608571 89891559588071793 64791294818269430 := by decide +kernel

theorem block1360 : Check 12 5 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))
    4973732343147236059696 4589140799058231254128 4258481011582836559627 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))
      (fun i => ([1364796641091296143494, 153067797719208111205, 35558565321795162019, 7088830241693966313, 1060222373280044301, 124715712316608571] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1361.1
    · exact block1380.1
    · exact block1381.1
    · exact block1382.1
    · exact block1383.1
    · exact block1384.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))
      (fun i => ([1350195414774280742252, 141618130055690257306, 31680295524055972628, 6061709404383521278, 846737256341362926, 89891559588071793] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1361.2.1
    · exact block1380.2.1
    · exact block1381.2.1
    · exact block1382.2.1
    · exact block1383.2.1
    · exact block1384.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 0 start)))
      (fun i => ([1338548184947484127107, 131453766650006303640, 28316644896162745135, 5204483477427067305, 678717058255369807, 64791294818269430] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1361.2.2
    · exact block1380.2.2
    · exact block1381.2.2
    · exact block1382.2.2
    · exact block1383.2.2
    · exact block1384.2.2


theorem block1386 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    199721540458595024257 182540427089660863620 167359231830246348250 := by decide +kernel

theorem block1387 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    46613245659260098060 41232385790571809443 36604508420211062450 := by decide +kernel

theorem block1388 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    8689474392625046120 7350523081169089491 6245546408700897827 := by decide +kernel

theorem block1389 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    1233478715138210195 970315531007313086 766283182002219230 := by decide +kernel

theorem block1390 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start))))
    139882383646516986 98910637961658279 69939573854451087 := by decide +kernel

theorem block1385 : Check 12 4 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start)))
    822884328178443913633 721444734561914038164 635728508006498628450 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start)))
      (fun i => ([199721540458595024257, 46613245659260098060, 8689474392625046120, 1233478715138210195, 139882383646516986] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1386.1
    · exact block1387.1
    · exact block1388.1
    · exact block1389.1
    · exact block1390.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start)))
      (fun i => ([182540427089660863620, 41232385790571809443, 7350523081169089491, 970315531007313086, 98910637961658279] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1386.2.1
    · exact block1387.2.1
    · exact block1388.2.1
    · exact block1389.2.1
    · exact block1390.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 0 start)))
      (fun i => ([167359231830246348250, 36604508420211062450, 6245546408700897827, 766283182002219230, 69939573854451087] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1386.2.2
    · exact block1387.2.2
    · exact block1388.2.2
    · exact block1389.2.2
    · exact block1390.2.2


theorem block1391 : Check 12 3 (many cos30 30 13 2 (many cos30 30 14 3 (many cos30 30 15 0 start)))
    141702533428152796302 119788094072411431369 101888827992369334909 := by decide +kernel

theorem block1392 : Check 12 2 (many cos30 30 13 3 (many cos30 30 14 3 (many cos30 30 15 0 start)))
    19850948764263629049 15887110473490558618 12804725460755496687 := by decide +kernel

theorem block1393 : Check 12 1 (many cos30 30 13 4 (many cos30 30 14 3 (many cos30 30 15 0 start)))
    2247523217101739986 1653778923847472835 1223966418188112100 := by decide +kernel

theorem block1394 : Check 12 0 (many cos30 30 13 5 (many cos30 30 14 3 (many cos30 30 15 0 start)))
    211920901247665616 138476082911123229 90484824410964046 := by decide +kernel

theorem block1359 : Check 13 5 (many cos30 30 14 3 (many cos30 30 15 0 start))
    20645336189406941870618 18002814294014027350096 15816510076039235792919 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 5 (many cos30 30 14 3 (many cos30 30 15 0 start))
      (fun i => ([4973732343147236059696, 822884328178443913633, 141702533428152796302, 19850948764263629049, 2247523217101739986, 211920901247665616] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1360.1
    · exact block1385.1
    · exact block1391.1
    · exact block1392.1
    · exact block1393.1
    · exact block1394.1
  · refine merge cos30 30 (charge 832 3 2) 12 5 (many cos30 30 14 3 (many cos30 30 15 0 start))
      (fun i => ([4589140799058231254128, 721444734561914038164, 119788094072411431369, 15887110473490558618, 1653778923847472835, 138476082911123229] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1360.2.1
    · exact block1385.2.1
    · exact block1391.2.1
    · exact block1392.2.1
    · exact block1393.2.1
    · exact block1394.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 5 (many cos30 30 14 3 (many cos30 30 15 0 start))
      (fun i => ([4258481011582836559627, 635728508006498628450, 101888827992369334909, 12804725460755496687, 1223966418188112100, 90484824410964046] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1360.2.2
    · exact block1385.2.2
    · exact block1391.2.2
    · exact block1392.2.2
    · exact block1393.2.2
    · exact block1394.2.2


theorem block1397 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start))))
    240215005889888313448 218251593739498920005 198915416346332756321 := by decide +kernel

theorem block1398 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start))))
    55044158934439297232 48464530267264065068 42836237435033860582 := by decide +kernel

theorem block1399 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start))))
    9837390904556920398 8262538205363327193 6972351882973613029 := by decide +kernel

theorem block1400 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start))))
    1353013897856320015 1053959215323854482 824339857384854348 := by decide +kernel

theorem block1401 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start))))
    150070464546672395 104820495945191388 73214515616953977 := by decide +kernel

theorem block1396 : Check 12 4 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start)))
    962363231238917779656 839672575631817698813 736492068704156956441 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start)))
      (fun i => ([240215005889888313448, 55044158934439297232, 9837390904556920398, 1353013897856320015, 150070464546672395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1397.1
    · exact block1398.1
    · exact block1399.1
    · exact block1400.1
    · exact block1401.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start)))
      (fun i => ([218251593739498920005, 48464530267264065068, 8262538205363327193, 1053959215323854482, 104820495945191388] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1397.2.1
    · exact block1398.2.1
    · exact block1399.2.1
    · exact block1400.2.1
    · exact block1401.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 0 (many cos30 30 14 4 (many cos30 30 15 0 start)))
      (fun i => ([198915416346332756321, 42836237435033860582, 6972351882973613029, 824339857384854348, 73214515616953977] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1397.2.2
    · exact block1398.2.2
    · exact block1399.2.2
    · exact block1400.2.2
    · exact block1401.2.2


theorem block1402 : Check 12 3 (many cos30 30 13 1 (many cos30 30 14 4 (many cos30 30 15 0 start)))
    161417110333775085970 135695013493403788249 114815993702550515663 := by decide +kernel

theorem block1403 : Check 12 2 (many cos30 30 13 2 (many cos30 30 14 4 (many cos30 30 15 0 start)))
    21950173421280352213 17427577203988403936 13939008313044947607 := by decide +kernel

theorem block1404 : Check 12 1 (many cos30 30 13 3 (many cos30 30 14 4 (many cos30 30 15 0 start)))
    2428313415014109894 1768125927785459998 1295147548165942672 := by decide +kernel

theorem block1405 : Check 12 0 (many cos30 30 13 4 (many cos30 30 14 4 (many cos30 30 15 0 start)))
    225060519354991676 145192718839937993 93667808394603377 := by decide +kernel

theorem block1395 : Check 13 4 (many cos30 30 14 4 (many cos30 30 15 0 start))
    2861811273609978303952 2402397649665343427093 2032499624313263643849 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 4 (many cos30 30 14 4 (many cos30 30 15 0 start))
      (fun i => ([962363231238917779656, 161417110333775085970, 21950173421280352213, 2428313415014109894, 225060519354991676] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1396.1
    · exact block1402.1
    · exact block1403.1
    · exact block1404.1
    · exact block1405.1
  · refine merge cos30 30 (charge 832 3 2) 12 4 (many cos30 30 14 4 (many cos30 30 15 0 start))
      (fun i => ([839672575631817698813, 135695013493403788249, 17427577203988403936, 1768125927785459998, 145192718839937993] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1396.2.1
    · exact block1402.2.1
    · exact block1403.2.1
    · exact block1404.2.1
    · exact block1405.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 4 (many cos30 30 14 4 (many cos30 30 15 0 start))
      (fun i => ([736492068704156956441, 114815993702550515663, 13939008313044947607, 1295147548165942672, 93667808394603377] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1396.2.2
    · exact block1402.2.2
    · exact block1403.2.2
    · exact block1404.2.2
    · exact block1405.2.2


theorem block1406 : Check 13 3 (many cos30 30 14 5 (many cos30 30 15 0 start))
    361623705680012464512 291238509806841718063 236722766785678190384 := by decide +kernel

theorem block1407 : Check 13 2 (many cos30 30 14 6 (many cos30 30 15 0 start))
    38880350564623129450 29442439341069928983 22515913501017890287 := by decide +kernel

theorem block1408 : Check 13 1 (many cos30 30 14 7 (many cos30 30 15 0 start))
    3561462053887004294 2465768507767463620 1720236067166839975 := by decide +kernel

theorem block1409 : Check 13 0 (many cos30 30 14 8 (many cos30 30 15 0 start))
    282540113482145670 173070871112685521 106015128466339463 := by decide +kernel

theorem block2 : Check 14 8 (many cos30 30 15 0 start)
    991860940276032226752274352 1420135667434549478689454048 2640523438326246851156953936 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 13 8 (many cos30 30 15 0 start)
      (fun i => ([849640138710097433778386848, 6684874019248668887399130, 197205852521928450097945, 20645336189406941870618, 2861811273609978303952, 361623705680012464512, 38880350564623129450, 3561462053887004294, 282540113482145670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3.1
    · exact block907.1
    · exact block1244.1
    · exact block1359.1
    · exact block1395.1
    · exact block1406.1
    · exact block1407.1
    · exact block1408.1
    · exact block1409.1
  · refine merge cos30 30 (charge 832 3 2) 13 8 (many cos30 30 15 0 start)
      (fun i => ([1274258110205618469676922304, 7116997893820430300540563, 184575136093684275990615, 18002814294014027350096, 2402397649665343427093, 291238509806841718063, 29442439341069928983, 2465768507767463620, 173070871112685521] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3.2.1
    · exact block907.2.1
    · exact block1244.2.1
    · exact block1359.2.1
    · exact block1395.2.1
    · exact block1406.2.1
    · exact block1407.2.1
    · exact block1408.2.1
    · exact block1409.2.1
  · refine merge cos30 30 (charge 832 3 3) 13 8 (many cos30 30 15 0 start)
      (fun i => ([2488094486099831551993503984, 7693648212958112812918850, 174125360259907461042950, 15816510076039235792919, 2032499624313263643849, 236722766785678190384, 22515913501017890287, 1720236067166839975, 106015128466339463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3.2.2
    · exact block907.2.2
    · exact block1244.2.2
    · exact block1359.2.2
    · exact block1395.2.2
    · exact block1406.2.2
    · exact block1407.2.2
    · exact block1408.2.2
    · exact block1409.2.2


theorem block1419 : Check 5 7 (many cos30 30 6 0 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    898781001076130658300467 1167586734438569192163384 1529561594583796399142271 := by decide +kernel

theorem block1420 : Check 5 6 (many cos30 30 6 1 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    29648934616618137940748 34990431312599693564345 41439115428423650536222 := by decide +kernel

theorem block1421 : Check 5 5 (many cos30 30 6 2 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    747042969714916688848 823038444870213361175 908015975970803327074 := by decide +kernel

theorem block1422 : Check 5 4 (many cos30 30 6 3 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    12730739365079057878 13177858884223477157 13657222871278834289 := by decide +kernel

theorem block1423 : Check 5 3 (many cos30 30 6 4 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    919247337943794174 890628393252052791 863007871379005694 := by decide +kernel

theorem block1424 : Check 5 2 (many cos30 30 6 5 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    192986780956599743 185555181979236060 178417462103367764 := by decide +kernel

theorem block1425 : Check 5 1 (many cos30 30 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    25820531717637859 24677088599634582 23584406684289027 := by decide +kernel

theorem block1426 : Check 5 0 (many cos30 30 6 7 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))))
    2472615723042529 2360729092790274 2253905367344674 := by decide +kernel

theorem block1418 : Check 6 7 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    1380838651906133138509291 1730912605163173107649962 2190420610223820347652931 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 5 7 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
      (fun i => ([898781001076130658300467, 29648934616618137940748, 747042969714916688848, 12730739365079057878, 919247337943794174, 192986780956599743, 25820531717637859, 2472615723042529] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1419.1
    · exact block1420.1
    · exact block1421.1
    · exact block1422.1
    · exact block1423.1
    · exact block1424.1
    · exact block1425.1
    · exact block1426.1
  · refine merge cos30 30 (charge 832 3 2) 5 7 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
      (fun i => ([1167586734438569192163384, 34990431312599693564345, 823038444870213361175, 13177858884223477157, 890628393252052791, 185555181979236060, 24677088599634582, 2360729092790274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1419.2.1
    · exact block1420.2.1
    · exact block1421.2.1
    · exact block1422.2.1
    · exact block1423.2.1
    · exact block1424.2.1
    · exact block1425.2.1
    · exact block1426.2.1
  · refine merge cos30 30 (charge 832 3 3) 5 7 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
      (fun i => ([1529561594583796399142271, 41439115428423650536222, 908015975970803327074, 13657222871278834289, 863007871379005694, 178417462103367764, 23584406684289027, 2253905367344674] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1419.2.2
    · exact block1420.2.2
    · exact block1421.2.2
    · exact block1422.2.2
    · exact block1423.2.2
    · exact block1424.2.2
    · exact block1425.2.2
    · exact block1426.2.2


theorem block1427 : Check 6 6 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    26455986021593391335425 29990573413212800244308 34115711103439242602907 := by decide +kernel

theorem block1428 : Check 6 5 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    431016836284600581927 445033418204567535556 460746965482761934660 := by decide +kernel

theorem block1429 : Check 6 4 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    27701445306392068582 26787461261672527498 25907223928501587583 := by decide +kernel

theorem block1430 : Check 6 3 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    3200209140524217415 3084762396324265559 2973537580933678513 := by decide +kernel

theorem block1431 : Check 6 2 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    240402552119727253 232031697975161907 223953649700955693 := by decide +kernel

theorem block1432 : Check 6 1 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    10614431118757751 10325081203705923 10043752502338293 := by decide +kernel

theorem block1433 : Check 6 0 (many cos30 30 7 7 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    131814433907753 130412538705510 129025553176660 := by decide +kernel

theorem block1417 : Check 7 7 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    1797142714913243607421317 2197551963802769403829746 2715817527486815947489029 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 7 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([1380838651906133138509291, 26455986021593391335425, 431016836284600581927, 27701445306392068582, 3200209140524217415, 240402552119727253, 10614431118757751, 131814433907753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1418.1
    · exact block1427.1
    · exact block1428.1
    · exact block1429.1
    · exact block1430.1
    · exact block1431.1
    · exact block1432.1
    · exact block1433.1
  · refine merge cos30 30 (charge 832 3 2) 6 7 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([1730912605163173107649962, 29990573413212800244308, 445033418204567535556, 26787461261672527498, 3084762396324265559, 232031697975161907, 10325081203705923, 130412538705510] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1418.2.1
    · exact block1427.2.1
    · exact block1428.2.1
    · exact block1429.2.1
    · exact block1430.2.1
    · exact block1431.2.1
    · exact block1432.2.1
    · exact block1433.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 7 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([2190420610223820347652931, 34115711103439242602907, 460746965482761934660, 25907223928501587583, 2973537580933678513, 223953649700955693, 10043752502338293, 129025553176660] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1418.2.2
    · exact block1427.2.2
    · exact block1428.2.2
    · exact block1429.2.2
    · exact block1430.2.2
    · exact block1431.2.2
    · exact block1432.2.2
    · exact block1433.2.2


theorem block1435 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    18074756756303733589552 20101721345215454699685 22423664539764647562856 := by decide +kernel

theorem block1436 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    336444018499375778038 339969151860686171268 344302363409135265047 := by decide +kernel

theorem block1437 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    28220768925697695044 27293188002766221707 26397739663246692062 := by decide +kernel

theorem block1438 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    2923409929154077618 2823755256955453357 2727530438294911616 := by decide +kernel

theorem block1439 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    190540577878571872 184566674790066547 178781631870642711 := by decide +kernel

theorem block1440 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    6602951457806152 6455614147105936 6311648822158154 := by decide +kernel

theorem block1441 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    14618225271798 14566267902231 14514495204072 := by decide +kernel

theorem block1434 : Check 7 6 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    24320075143439930473064 26316279700929540648217 28619682507746759802516 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([18074756756303733589552, 336444018499375778038, 28220768925697695044, 2923409929154077618, 190540577878571872, 6602951457806152, 14618225271798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1435.1
    · exact block1436.1
    · exact block1437.1
    · exact block1438.1
    · exact block1439.1
    · exact block1440.1
    · exact block1441.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([20101721345215454699685, 339969151860686171268, 27293188002766221707, 2823755256955453357, 184566674790066547, 6455614147105936, 14566267902231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1435.2.1
    · exact block1436.2.1
    · exact block1437.2.1
    · exact block1438.2.1
    · exact block1439.2.1
    · exact block1440.2.1
    · exact block1441.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([22423664539764647562856, 344302363409135265047, 26397739663246692062, 2727530438294911616, 178781631870642711, 6311648822158154, 14514495204072] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1435.2.2
    · exact block1436.2.2
    · exact block1437.2.2
    · exact block1438.2.2
    · exact block1439.2.2
    · exact block1440.2.2
    · exact block1441.2.2


theorem block1442 : Check 7 5 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    678135661434807498503 663845875603776328199 650394513368900182852 := by decide +kernel

theorem block1443 : Check 7 4 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    45913763757028301500 44564385399483773996 43255455670664883220 := by decide +kernel

theorem block1444 : Check 7 3 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    2041477623868566801 1990910014952090995 1941636281584084368 := by decide +kernel

theorem block1445 : Check 7 2 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    40025760399882511 39670646229423240 39326726695171954 := by decide +kernel

theorem block1446 : Check 7 1 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    5128377987711349 5255848903587691 5386784845031148 := by decide +kernel

theorem block1447 : Check 7 0 (many cos30 30 8 7 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    1607936476379975 1669116887791212 1732625154062035 := by decide +kernel

theorem block1416 : Check 8 7 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2208615644443456978115569 2635365097628265429127564 3184354128239700904079373 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 7 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([1797142714913243607421317, 24320075143439930473064, 678135661434807498503, 45913763757028301500, 2041477623868566801, 40025760399882511, 5128377987711349, 1607936476379975] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1417.1
    · exact block1434.1
    · exact block1442.1
    · exact block1443.1
    · exact block1444.1
    · exact block1445.1
    · exact block1446.1
    · exact block1447.1
  · refine merge cos30 30 (charge 832 3 2) 7 7 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([2197551963802769403829746, 26316279700929540648217, 663845875603776328199, 44564385399483773996, 1990910014952090995, 39670646229423240, 5255848903587691, 1669116887791212] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1417.2.1
    · exact block1434.2.1
    · exact block1442.2.1
    · exact block1443.2.1
    · exact block1444.2.1
    · exact block1445.2.1
    · exact block1446.2.1
    · exact block1447.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 7 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([2715817527486815947489029, 28619682507746759802516, 650394513368900182852, 43255455670664883220, 1941636281584084368, 39326726695171954, 5386784845031148, 1732625154062035] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1417.2.2
    · exact block1434.2.2
    · exact block1442.2.2
    · exact block1443.2.2
    · exact block1444.2.2
    · exact block1445.2.2
    · exact block1446.2.2
    · exact block1447.2.2


theorem block1450 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    12903566944526938727371 14122968845828431257065 15499707164922613173042 := by decide +kernel

theorem block1451 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    281585565802578560444 280715746600032926781 280298173259994758121 := by decide +kernel

theorem block1452 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    26582167137278688926 25753092146885555773 24950767718779651397 := by decide +kernel

theorem block1453 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    2472453400193560712 2395186066770643429 2320352769194673118 := by decide +kernel

theorem block1454 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    139100763765124150 135302860829729689 131610116577712582 := by decide +kernel

theorem block1455 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    3501218631603868 3440556034657295 3380975885009549 := by decide +kernel

theorem block1456 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    12680704419726 12722828977461 12765093470511 := by decide +kernel

theorem block1449 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    18307173535271553103299 19453107192144106556961 20763824142555032018986 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([12903566944526938727371, 281585565802578560444, 26582167137278688926, 2472453400193560712, 139100763765124150, 3501218631603868, 12680704419726] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1450.1
    · exact block1451.1
    · exact block1452.1
    · exact block1453.1
    · exact block1454.1
    · exact block1455.1
    · exact block1456.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([14122968845828431257065, 280715746600032926781, 25753092146885555773, 2395186066770643429, 135302860829729689, 3440556034657295, 12722828977461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1450.2.1
    · exact block1451.2.1
    · exact block1452.2.1
    · exact block1453.2.1
    · exact block1454.2.1
    · exact block1455.2.1
    · exact block1456.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([15499707164922613173042, 280298173259994758121, 24950767718779651397, 2320352769194673118, 131610116577712582, 3380975885009549, 12765093470511] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1450.2.2
    · exact block1451.2.2
    · exact block1452.2.2
    · exact block1453.2.2
    · exact block1454.2.2
    · exact block1455.2.2
    · exact block1456.2.2


theorem block1457 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    594634755197785557206 580883720787545385602 567710414164266516344 := by decide +kernel

theorem block1458 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    37625471712772310043 36621513217188308454 35644914495336361054 := by decide +kernel

theorem block1459 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    1409207177917084990 1379548627352986868 1350566498555208198 := by decide +kernel

theorem block1460 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    31878305813037604 32098114273847708 32329015628541387 := by decide +kernel

theorem block1461 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    8613647168920803 8859024216669387 9112039769482014 := by decide +kernel

theorem block1462 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    2049129103230166 2137357427142906 2229384553741226 := by decide +kernel

theorem block1448 : Check 8 6 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    27935227806792220540511 28851271685953088708513 29940785778013275108066 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([18307173535271553103299, 594634755197785557206, 37625471712772310043, 1409207177917084990, 31878305813037604, 8613647168920803, 2049129103230166] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1449.1
    · exact block1457.1
    · exact block1458.1
    · exact block1459.1
    · exact block1460.1
    · exact block1461.1
    · exact block1462.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([19453107192144106556961, 580883720787545385602, 36621513217188308454, 1379548627352986868, 32098114273847708, 8859024216669387, 2137357427142906] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1449.2.1
    · exact block1457.2.1
    · exact block1458.2.1
    · exact block1459.2.1
    · exact block1460.2.1
    · exact block1461.2.1
    · exact block1462.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([20763824142555032018986, 567710414164266516344, 35644914495336361054, 1350566498555208198, 32329015628541387, 9112039769482014, 2229384553741226] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1449.2.2
    · exact block1457.2.2
    · exact block1458.2.2
    · exact block1459.2.2
    · exact block1460.2.2
    · exact block1461.2.2
    · exact block1462.2.2


theorem block1463 : Check 8 5 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    850169252881391637795 830621929511254299847 811665545129661245897 := by decide +kernel

theorem block1464 : Check 8 4 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    29222953514488994496 28782151768725476307 28355036687169795400 := by decide +kernel

theorem block1465 : Check 8 3 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1377856008490708016 1409150950843384598 1441682997261115256 := by decide +kernel

theorem block1466 : Check 8 2 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    261183404497736953 270825393270531381 280855811383094332 := by decide +kernel

theorem block1467 : Check 8 1 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    36906618874746319 38611741078076423 40397580636614515 := by decide +kernel

theorem block1468 : Check 8 0 (many cos30 30 9 7 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    3100650952745816 3265671981272937 3439475662304699 := by decide +kernel

theorem block1415 : Check 9 7 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    2680269523625796995253119 3118102981068563839236206 3680659061147911485198301 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 7 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([2208615644443456978115569, 27935227806792220540511, 850169252881391637795, 29222953514488994496, 1377856008490708016, 261183404497736953, 36906618874746319, 3100650952745816] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1416.1
    · exact block1448.1
    · exact block1463.1
    · exact block1464.1
    · exact block1465.1
    · exact block1466.1
    · exact block1467.1
    · exact block1468.1
  · refine merge cos30 30 (charge 832 3 2) 8 7 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([2635365097628265429127564, 28851271685953088708513, 830621929511254299847, 28782151768725476307, 1409150950843384598, 270825393270531381, 38611741078076423, 3265671981272937] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1416.2.1
    · exact block1448.2.1
    · exact block1463.2.1
    · exact block1464.2.1
    · exact block1465.2.1
    · exact block1466.2.1
    · exact block1467.2.1
    · exact block1468.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 7 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([3184354128239700904079373, 29940785778013275108066, 811665545129661245897, 28355036687169795400, 1441682997261115256, 280855811383094332, 40397580636614515, 3439475662304699] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1416.2.2
    · exact block1448.2.2
    · exact block1463.2.2
    · exact block1464.2.2
    · exact block1465.2.2
    · exact block1466.2.2
    · exact block1467.2.2
    · exact block1468.2.2


theorem block1472 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    9732716269369391634900 10520091614251892168490 11399336925465203415500 := by decide +kernel

theorem block1473 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    242189720502385075354 239837315901726461422 237772829061590706529 := by decide +kernel

theorem block1474 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    23588536417900851485 22907288741804772598 22246242759796904766 := by decide +kernel

theorem block1475 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    1987636683981352575 1931790776739355112 1877526916670600625 := by decide +kernel

theorem block1476 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    95993516703668361 93755740450536048 91571221063518638 := by decide +kernel

theorem block1477 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    1622702017551978 1602308143776209 1582181843347455 := by decide +kernel

theorem block1478 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    97705916497536 98609525245789 99521490793705 := by decide +kernel

theorem block1471 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    14395683225883986268968 15104478585740542293498 15910076987803980261408 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([9732716269369391634900, 242189720502385075354, 23588536417900851485, 1987636683981352575, 95993516703668361, 1622702017551978, 97705916497536] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1472.1
    · exact block1473.1
    · exact block1474.1
    · exact block1475.1
    · exact block1476.1
    · exact block1477.1
    · exact block1478.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([10520091614251892168490, 239837315901726461422, 22907288741804772598, 1931790776739355112, 93755740450536048, 1602308143776209, 98609525245789] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1472.2.1
    · exact block1473.2.1
    · exact block1474.2.1
    · exact block1475.2.1
    · exact block1476.2.1
    · exact block1477.2.1
    · exact block1478.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([11399336925465203415500, 237772829061590706529, 22246242759796904766, 1877526916670600625, 91571221063518638, 1582181843347455, 99521490793705] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1472.2.2
    · exact block1473.2.2
    · exact block1474.2.2
    · exact block1475.2.2
    · exact block1476.2.2
    · exact block1477.2.2
    · exact block1478.2.2


theorem block1479 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    504793075320669085446 493363312805394448471 482329345376800169338 := by decide +kernel

theorem block1480 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    29329683927551455806 28632074890605753828 27951504647554055382 := by decide +kernel

theorem block1481 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    944054557410004881 928466113566994487 913213147046599698 := by decide +kernel

theorem block1482 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    37354343550885360 38064069208491894 38793792733133099 := by decide +kernel

theorem block1483 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    12046368704046215 12425017112221437 12816501299378525 := by decide +kernel

theorem block1484 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    2347450574272377 2455791446637422 2569132528486520 := by decide +kernel

theorem block1470 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    22375458076650846215448 22902995561560509388222 23533169217693537325904 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([14395683225883986268968, 504793075320669085446, 29329683927551455806, 944054557410004881, 37354343550885360, 12046368704046215, 2347450574272377] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1471.1
    · exact block1479.1
    · exact block1480.1
    · exact block1481.1
    · exact block1482.1
    · exact block1483.1
    · exact block1484.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([15104478585740542293498, 493363312805394448471, 28632074890605753828, 928466113566994487, 38064069208491894, 12425017112221437, 2455791446637422] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1471.2.1
    · exact block1479.2.1
    · exact block1480.2.1
    · exact block1481.2.1
    · exact block1482.2.1
    · exact block1483.2.1
    · exact block1484.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([15910076987803980261408, 482329345376800169338, 27951504647554055382, 913213147046599698, 38793792733133099, 12816501299378525, 2569132528486520] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1471.2.2
    · exact block1479.2.2
    · exact block1480.2.2
    · exact block1481.2.2
    · exact block1482.2.2
    · exact block1483.2.2
    · exact block1484.2.2


theorem block1485 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    677359288002158311227 663340086314929895425 649702675164487616693 := by decide +kernel

theorem block1486 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    22625900633859160083 22451699417731034406 22287490405425063074 := by decide +kernel

theorem block1487 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1642335763788573431 1689040341036841010 1737446837224970610 := by decide +kernel

theorem block1488 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    306772132513426477 318307331693481070 330310059668497659 := by decide +kernel

theorem block1489 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    37431311614146781 39149049033276756 40946918335373880 := by decide +kernel

theorem block1490 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2690947232578580 2824129880323395 2963904116875888 := by decide +kernel

theorem block1469 : Check 9 6 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    32205081637170490869664 32564516138302590050514 33032168150453199088212 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([22375458076650846215448, 677359288002158311227, 22625900633859160083, 1642335763788573431, 306772132513426477, 37431311614146781, 2690947232578580] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1470.1
    · exact block1485.1
    · exact block1486.1
    · exact block1487.1
    · exact block1488.1
    · exact block1489.1
    · exact block1490.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([22902995561560509388222, 663340086314929895425, 22451699417731034406, 1689040341036841010, 318307331693481070, 39149049033276756, 2824129880323395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1470.2.1
    · exact block1485.2.1
    · exact block1486.2.1
    · exact block1487.2.1
    · exact block1488.2.1
    · exact block1489.2.1
    · exact block1490.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([23533169217693537325904, 649702675164487616693, 22287490405425063074, 1737446837224970610, 330310059668497659, 40946918335373880, 2963904116875888] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1470.2.2
    · exact block1485.2.2
    · exact block1486.2.2
    · exact block1487.2.2
    · exact block1488.2.2
    · exact block1489.2.2
    · exact block1490.2.2


theorem block1492 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    529006156546280806153 519574780804528990799 510385368064715730477 := by decide +kernel

theorem block1493 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    18700000482898151926 18734058633598789603 18777341918149323724 := by decide +kernel

theorem block1494 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2017812904590925898 2080238626942177841 2144899199638243747 := by decide +kernel

theorem block1495 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    343830268218381836 356852840468860535 370399961363339832 := by decide +kernel

theorem block1496 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    36277575192064299 37898341468810253 39592248696134356 := by decide +kernel

theorem block1497 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2174992462022087 2271534748113445 2372362296414438 := by decide +kernel

theorem block1491 : Check 9 5 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    827196904790519758917 821777695885157293749 816830047629981914653 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([529006156546280806153, 18700000482898151926, 2017812904590925898, 343830268218381836, 36277575192064299, 2174992462022087] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1492.1
    · exact block1493.1
    · exact block1494.1
    · exact block1495.1
    · exact block1496.1
    · exact block1497.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([519574780804528990799, 18734058633598789603, 2080238626942177841, 356852840468860535, 37898341468810253, 2271534748113445] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1492.2.1
    · exact block1493.2.1
    · exact block1494.2.1
    · exact block1495.2.1
    · exact block1496.2.1
    · exact block1497.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([510385368064715730477, 18777341918149323724, 2144899199638243747, 370399961363339832, 39592248696134356, 2372362296414438] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1492.2.2
    · exact block1493.2.2
    · exact block1494.2.2
    · exact block1495.2.2
    · exact block1496.2.2
    · exact block1497.2.2


theorem block1498 : Check 9 4 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    46702172527023099207 47907753922169038334 49160969986555367312 := by decide +kernel

theorem block1499 : Check 9 3 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    5478972376114437657 5667296149075470756 5862526511922679694 := by decide +kernel

theorem block1500 : Check 9 2 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    460498768319041721 476763181708678879 493614471433936408 := by decide +kernel

theorem block1501 : Check 9 1 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    17213862715729546 17735732551037159 18273674466451473 := by decide +kernel

theorem block1502 : Check 9 0 (many cos30 30 10 7 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    6646648282999 6630709669894 6614809277464 := by decide +kernel

theorem block1414 : Check 10 7 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    3217087207220356103140315 3659951721715864841575550 4229111122075747119781593 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 7 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([2680269523625796995253119, 32205081637170490869664, 827196904790519758917, 46702172527023099207, 5478972376114437657, 460498768319041721, 17213862715729546, 6646648282999] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1415.1
    · exact block1469.1
    · exact block1491.1
    · exact block1498.1
    · exact block1499.1
    · exact block1500.1
    · exact block1501.1
    · exact block1502.1
  · refine merge cos30 30 (charge 832 3 2) 9 7 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([3118102981068563839236206, 32564516138302590050514, 821777695885157293749, 47907753922169038334, 5667296149075470756, 476763181708678879, 17735732551037159, 6630709669894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1415.2.1
    · exact block1469.2.1
    · exact block1491.2.1
    · exact block1498.2.1
    · exact block1499.2.1
    · exact block1500.2.1
    · exact block1501.2.1
    · exact block1502.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 7 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([3680659061147911485198301, 33032168150453199088212, 816830047629981914653, 49160969986555367312, 5862526511922679694, 493614471433936408, 18273674466451473, 6614809277464] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1415.2.2
    · exact block1469.2.2
    · exact block1491.2.2
    · exact block1498.2.2
    · exact block1499.2.2
    · exact block1500.2.2
    · exact block1501.2.2
    · exact block1502.2.2


theorem block1507 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    7770020349284277076258 8322659747042254712861 8934709629702721247226 := by decide +kernel

theorem block1508 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    210474642154195625273 207881595555925122887 205487826443662831876 := by decide +kernel

theorem block1509 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    20323659344504562377 19784604528537804785 19260178308058768800 := by decide +kernel

theorem block1510 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    1571035811775245766 1531537314986951071 1493041464339512046 := by decide +kernel

theorem block1511 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    65271155199674970 63974147883472953 62703629692430227 := by decide +kernel

theorem block1512 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    777585492870528 772608512909948 767690477218575 := by decide +kernel

theorem block1513 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    214753710188464 217704747876911 220696337243980 := by decide +kernel

theorem block1506 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    11782329463588942840586 12264877205253912987005 12810271272067916120698 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([7770020349284277076258, 210474642154195625273, 20323659344504562377, 1571035811775245766, 65271155199674970, 777585492870528, 214753710188464] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1507.1
    · exact block1508.1
    · exact block1509.1
    · exact block1510.1
    · exact block1511.1
    · exact block1512.1
    · exact block1513.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([8322659747042254712861, 207881595555925122887, 19784604528537804785, 1531537314986951071, 63974147883472953, 772608512909948, 217704747876911] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1507.2.1
    · exact block1508.2.1
    · exact block1509.2.1
    · exact block1510.2.1
    · exact block1511.2.1
    · exact block1512.2.1
    · exact block1513.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([8934709629702721247226, 205487826443662831876, 19260178308058768800, 1493041464339512046, 62703629692430227, 767690477218575, 220696337243980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1507.2.2
    · exact block1508.2.2
    · exact block1509.2.2
    · exact block1510.2.2
    · exact block1511.2.2
    · exact block1512.2.2
    · exact block1513.2.2


theorem block1514 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    422623891188510846111 413647495904158673397 404942944119137199405 := by decide +kernel

theorem block1515 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    22585294769045656193 22109117682029633743 21643379818704359533 := by decide +kernel

theorem block1516 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    660740747452863869 653435051855609909 646315511434095609 := by decide +kernel

theorem block1517 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    48824389265092311 49969000925214953 51145419378606611 := by decide +kernel

theorem block1518 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    14542494610021817 15025554151111608 15525702031166651 := by decide +kernel

theorem block1519 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    2456187537171675 2572202561837762 2693697414792437 := by decide +kernel

theorem block1505 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    18329319571977395915242 18674785912905515312013 19087028104524675682578 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([11782329463588942840586, 422623891188510846111, 22585294769045656193, 660740747452863869, 48824389265092311, 14542494610021817, 2456187537171675] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1506.1
    · exact block1514.1
    · exact block1515.1
    · exact block1516.1
    · exact block1517.1
    · exact block1518.1
    · exact block1519.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([12264877205253912987005, 413647495904158673397, 22109117682029633743, 653435051855609909, 49969000925214953, 15025554151111608, 2572202561837762] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1506.2.1
    · exact block1514.2.1
    · exact block1515.2.1
    · exact block1516.2.1
    · exact block1517.2.1
    · exact block1518.2.1
    · exact block1519.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([12810271272067916120698, 404942944119137199405, 21643379818704359533, 646315511434095609, 51145419378606611, 15525702031166651, 2693697414792437] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1506.2.2
    · exact block1514.2.2
    · exact block1515.2.2
    · exact block1516.2.2
    · exact block1517.2.2
    · exact block1518.2.2
    · exact block1519.2.2


theorem block1520 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    538349538325213725457 528624000999114320766 519147837641944430433 := by decide +kernel

theorem block1521 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    18667652855192804285 18667488008368060007 18675977162854677820 := by decide +kernel

theorem block1522 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1882381624784334054 1939028727917637070 1997669534199495451 := by decide +kernel

theorem block1523 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    325271555723498822 337331425232419578 349867634182161176 := by decide +kernel

theorem block1524 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    34875503133133946 36404114456256811 38000441051445385 := by decide +kernel

theorem block1525 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2115410436681650 2207985252555284 2304611337338926 := by decide +kernel

theorem block1504 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    26295650919400171386978 26536658244951338237433 26848399723482394676558 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([18329319571977395915242, 538349538325213725457, 18667652855192804285, 1882381624784334054, 325271555723498822, 34875503133133946, 2115410436681650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1505.1
    · exact block1520.1
    · exact block1521.1
    · exact block1522.1
    · exact block1523.1
    · exact block1524.1
    · exact block1525.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([18674785912905515312013, 528624000999114320766, 18667488008368060007, 1939028727917637070, 337331425232419578, 36404114456256811, 2207985252555284] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1505.2.1
    · exact block1520.2.1
    · exact block1521.2.1
    · exact block1522.2.1
    · exact block1523.2.1
    · exact block1524.2.1
    · exact block1525.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([19087028104524675682578, 519147837641944430433, 18675977162854677820, 1997669534199495451, 349867634182161176, 38000441051445385, 2304611337338926] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1505.2.2
    · exact block1520.2.2
    · exact block1521.2.2
    · exact block1522.2.2
    · exact block1523.2.2
    · exact block1524.2.2
    · exact block1525.2.2


theorem block1527 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    415208878030109080910 409142499784545550585 403234463490927511574 := by decide +kernel

theorem block1528 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    16780763619894566784 16947556619085350405 17123814286879855334 := by decide +kernel

theorem block1529 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2282991910539497360 2353947260092714926 2427372131623079799 := by decide +kernel

theorem block1530 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    349273095103316059 362144416399290629 375514264075376197 := by decide +kernel

theorem block1531 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    32186820485213531 33530041311466223 34929642062988551 := by decide +kernel

theorem block1532 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1551722787978056 1609703998678612 1669851717998070 := by decide +kernel

theorem block1526 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    704902639026932308142 704481423523925915419 704456439370694374954 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([415208878030109080910, 16780763619894566784, 2282991910539497360, 349273095103316059, 32186820485213531, 1551722787978056] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1527.1
    · exact block1528.1
    · exact block1529.1
    · exact block1530.1
    · exact block1531.1
    · exact block1532.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([409142499784545550585, 16947556619085350405, 2353947260092714926, 362144416399290629, 33530041311466223, 1609703998678612] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1527.2.1
    · exact block1528.2.1
    · exact block1529.2.1
    · exact block1530.2.1
    · exact block1531.2.1
    · exact block1532.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([403234463490927511574, 17123814286879855334, 2427372131623079799, 375514264075376197, 34929642062988551, 1669851717998070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1527.2.2
    · exact block1528.2.2
    · exact block1529.2.2
    · exact block1530.2.2
    · exact block1531.2.2
    · exact block1532.2.2


theorem block1533 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    47875757675577861125 49197222777787192612 50565991021984105516 := by decide +kernel

theorem block1534 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    5385081983131262441 5559747330353493468 5740402925556947566 := by decide +kernel

theorem block1535 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    386335434967554647 398733042825659820 411535576487173692 := by decide +kernel

theorem block1536 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    10319800678534491 10574995516146149 10836618693769538 := by decide +kernel

theorem block1537 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    291315490597077 286721511647852 282199978700530 := by decide +kernel

theorem block1503 : Check 10 6 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    38583361715872922693222 38929572946356243613997 39355168155283647388822 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([26295650919400171386978, 704902639026932308142, 47875757675577861125, 5385081983131262441, 386335434967554647, 10319800678534491, 291315490597077] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1504.1
    · exact block1526.1
    · exact block1533.1
    · exact block1534.1
    · exact block1535.1
    · exact block1536.1
    · exact block1537.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([26536658244951338237433, 704481423523925915419, 49197222777787192612, 5559747330353493468, 398733042825659820, 10574995516146149, 286721511647852] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1504.2.1
    · exact block1526.2.1
    · exact block1533.2.1
    · exact block1534.2.1
    · exact block1535.2.1
    · exact block1536.2.1
    · exact block1537.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([26848399723482394676558, 704456439370694374954, 50565991021984105516, 5740402925556947566, 411535576487173692, 10836618693769538, 282199978700530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1504.2.2
    · exact block1526.2.2
    · exact block1533.2.2
    · exact block1534.2.2
    · exact block1535.2.2
    · exact block1536.2.2
    · exact block1537.2.2


theorem block1540 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    325024991360703512953 321520714097306029971 318123644077125505103 := by decide +kernel

theorem block1541 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    16198286033300016675 16466096414800278719 16744154130505794194 := by decide +kernel

theorem block1542 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2505819994290974744 2582241315917168485 2661226942686060595 := by decide +kernel

theorem block1543 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    339934150155096053 351927969686328107 364361576954106298 := by decide +kernel

theorem block1544 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    26945626432856027 27968724063246649 29030801151193067 := by decide +kernel

theorem block1545 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    952508667525641 980283076032445 1008867364589902 := by decide +kernel

theorem block1539 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    616621513869739656375 619894435440394575281 623517937093716696907 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([325024991360703512953, 16198286033300016675, 2505819994290974744, 339934150155096053, 26945626432856027, 952508667525641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1540.1
    · exact block1541.1
    · exact block1542.1
    · exact block1543.1
    · exact block1544.1
    · exact block1545.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([321520714097306029971, 16466096414800278719, 2582241315917168485, 351927969686328107, 27968724063246649, 980283076032445] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1540.2.1
    · exact block1541.2.1
    · exact block1542.2.1
    · exact block1543.2.1
    · exact block1544.2.1
    · exact block1545.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([318123644077125505103, 16744154130505794194, 2661226942686060595, 364361576954106298, 29030801151193067, 1008867364589902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1540.2.2
    · exact block1541.2.2
    · exact block1542.2.2
    · exact block1543.2.2
    · exact block1544.2.2
    · exact block1545.2.2


theorem block1546 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    48807827065481795063 50166985495110886891 51570960264347453926 := by decide +kernel

theorem block1547 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    5073830268608015396 5226854897555007588 5384721805821672953 := by decide +kernel

theorem block1548 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    302734636106460358 311365791262196322 320247086791918831 := by decide +kernel

theorem block1549 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    5613815212274306 5697844369803629 5783773754071810 := by decide +kernel

theorem block1550 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    1082140543702650 1049491477788554 1017827460915699 := by decide +kernel

theorem block1538 : Check 10 5 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    1332355499871775480765 1356037160871552977519 1380731451292486707935 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([616621513869739656375, 48807827065481795063, 5073830268608015396, 302734636106460358, 5613815212274306, 1082140543702650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1539.1
    · exact block1546.1
    · exact block1547.1
    · exact block1548.1
    · exact block1549.1
    · exact block1550.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([619894435440394575281, 50166985495110886891, 5226854897555007588, 311365791262196322, 5697844369803629, 1049491477788554] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1539.2.1
    · exact block1546.2.1
    · exact block1547.2.1
    · exact block1548.2.1
    · exact block1549.2.1
    · exact block1550.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([623517937093716696907, 51570960264347453926, 5384721805821672953, 320247086791918831, 5783773754071810, 1017827460915699] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1539.2.2
    · exact block1546.2.2
    · exact block1547.2.2
    · exact block1548.2.2
    · exact block1549.2.2
    · exact block1550.2.2


theorem block1551 : Check 10 4 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    90662242864861714869 93110667861978427491 95631495758663334245 := by decide +kernel

theorem block1552 : Check 10 3 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    4870692074863857304 4976340556643205611 5085122114533877661 := by decide +kernel

theorem block1553 : Check 10 2 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    207046674542878087 201422305692600609 196235491560864156 := by decide +kernel

theorem block1554 : Check 10 1 (many cos30 30 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    62119241777098347 57563287622426473 53378093534019469 := by decide +kernel

theorem block1555 : Check 10 0 (many cos30 30 11 7 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    17292077743842133 15300059666553071 13537518698899344 := by decide +kernel

theorem block1413 : Check 11 7 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    3897454326967451367410187 4347893704741054450584984 4925846921793477372321377 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 7 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([3217087207220356103140315, 38583361715872922693222, 1332355499871775480765, 90662242864861714869, 4870692074863857304, 207046674542878087, 62119241777098347, 17292077743842133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1414.1
    · exact block1503.1
    · exact block1538.1
    · exact block1551.1
    · exact block1552.1
    · exact block1553.1
    · exact block1554.1
    · exact block1555.1
  · refine merge cos30 30 (charge 832 3 2) 10 7 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([3659951721715864841575550, 38929572946356243613997, 1356037160871552977519, 93110667861978427491, 4976340556643205611, 201422305692600609, 57563287622426473, 15300059666553071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1414.2.1
    · exact block1503.2.1
    · exact block1538.2.1
    · exact block1551.2.1
    · exact block1552.2.1
    · exact block1553.2.1
    · exact block1554.2.1
    · exact block1555.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 7 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([4229111122075747119781593, 39355168155283647388822, 1380731451292486707935, 95631495758663334245, 5085122114533877661, 196235491560864156, 53378093534019469, 13537518698899344] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1414.2.2
    · exact block1503.2.2
    · exact block1538.2.2
    · exact block1551.2.2
    · exact block1552.2.2
    · exact block1553.2.2
    · exact block1554.2.2
    · exact block1555.2.2


theorem block1561 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    6549684234163301208323 6972312034196545653919 7437545931248437462871 := by decide +kernel

theorem block1562 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    185736683019340297256 183312906246208215085 181037043787830855009 := by decide +kernel

theorem block1563 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    17554686375354621863 17124468974346739012 16705020521547985047 := by decide +kernel

theorem block1564 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    1265356525610411296 1236578303923988226 1208462052998777553 := by decide +kernel

theorem block1565 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    46028675754869311 45236150101773413 44457761119871691 := by decide +kernel

theorem block1566 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    544320246521539 545537795750443 546791786907324 := by decide +kernel

theorem block1567 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    315967274333590 321241492023306 326603748489497 := by decide +kernel

theorem block1560 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    10045434270588386014423 10408369554976385887579 10816441365806849974135 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([6549684234163301208323, 185736683019340297256, 17554686375354621863, 1265356525610411296, 46028675754869311, 544320246521539, 315967274333590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1561.1
    · exact block1562.1
    · exact block1563.1
    · exact block1564.1
    · exact block1565.1
    · exact block1566.1
    · exact block1567.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([6972312034196545653919, 183312906246208215085, 17124468974346739012, 1236578303923988226, 45236150101773413, 545537795750443, 321241492023306] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1561.2.1
    · exact block1562.2.1
    · exact block1563.2.1
    · exact block1564.2.1
    · exact block1565.2.1
    · exact block1566.2.1
    · exact block1567.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([7437545931248437462871, 181037043787830855009, 16705020521547985047, 1208462052998777553, 44457761119871691, 546791786907324, 326603748489497] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1561.2.2
    · exact block1562.2.2
    · exact block1563.2.2
    · exact block1564.2.2
    · exact block1565.2.2
    · exact block1566.2.2
    · exact block1567.2.2


theorem block1568 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    358391555865058717394 351309572002709600847 344422046333393109128 := by decide +kernel

theorem block1569 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    17869857521018494786 17533031603946358717 17202952154409273342 := by decide +kernel

theorem block1570 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    511337444438478419 508539856348137745 505874410271829102 := by decide +kernel

theorem block1571 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    59116892572881988 60573567703509562 62071069938274841 := by decide +kernel

theorem block1572 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    15764122187208590 16297111969202900 16849117371413474 := by decide +kernel

theorem block1573 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    2403589872973050 2515870449161655 2633396066499335 := by decide +kernel

theorem block1559 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15517506978769662858951 15775260409717060257563 16080923581384369646799 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([10045434270588386014423, 358391555865058717394, 17869857521018494786, 511337444438478419, 59116892572881988, 15764122187208590, 2403589872973050] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1560.1
    · exact block1568.1
    · exact block1569.1
    · exact block1570.1
    · exact block1571.1
    · exact block1572.1
    · exact block1573.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([10408369554976385887579, 351309572002709600847, 17533031603946358717, 508539856348137745, 60573567703509562, 16297111969202900, 2515870449161655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1560.2.1
    · exact block1568.2.1
    · exact block1569.2.1
    · exact block1570.2.1
    · exact block1571.2.1
    · exact block1572.2.1
    · exact block1573.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([10816441365806849974135, 344422046333393109128, 17202952154409273342, 505874410271829102, 62071069938274841, 16849117371413474, 2633396066499335] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1560.2.2
    · exact block1568.2.2
    · exact block1569.2.2
    · exact block1570.2.2
    · exact block1571.2.2
    · exact block1572.2.2
    · exact block1573.2.2


theorem block1574 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    440757726864519039125 433855356675816157701 427126776005869364612 := by decide +kernel

theorem block1575 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    16461713091563653766 16557877849147317315 16662125537150347476 := by decide +kernel

theorem block1576 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2004342968520518113 2064180917172656325 2126041533878666370 := by decide +kernel

theorem block1577 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    318614271883811439 329964450504868033 341741234994218491 := by decide +kernel

theorem block1578 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    30505725801837608 31746545956174502 33038180374063537 := by decide +kernel

theorem block1579 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1532461362106349 1589359857670418 1648370927735552 := by decide +kernel

theorem block1558 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    22197419963734235824923 22390654831498962939931 22634805793874217202175 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([15517506978769662858951, 440757726864519039125, 16461713091563653766, 2004342968520518113, 318614271883811439, 30505725801837608, 1532461362106349] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1559.1
    · exact block1574.1
    · exact block1575.1
    · exact block1576.1
    · exact block1577.1
    · exact block1578.1
    · exact block1579.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([15775260409717060257563, 433855356675816157701, 16557877849147317315, 2064180917172656325, 329964450504868033, 31746545956174502, 1589359857670418] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1559.2.1
    · exact block1574.2.1
    · exact block1575.2.1
    · exact block1576.2.1
    · exact block1577.2.1
    · exact block1578.2.1
    · exact block1579.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([16080923581384369646799, 427126776005869364612, 16662125537150347476, 2126041533878666370, 341741234994218491, 33038180374063537, 1648370927735552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1559.2.2
    · exact block1574.2.2
    · exact block1575.2.2
    · exact block1576.2.2
    · exact block1577.2.2
    · exact block1578.2.2
    · exact block1579.2.2


theorem block1581 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    338423816388645059854 334462635475469545715 330614189737710062647 := by decide +kernel

theorem block1582 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15803454257934430665 16036023157977145538 16278003844334453268 := by decide +kernel

theorem block1583 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2369262760786169191 2440577189661461576 2514260254279385976 := by decide +kernel

theorem block1584 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    329050200529406519 340533949405518463 352435054439599228 := by decide +kernel

theorem block1585 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    26714162042759203 27724423390125488 28773031048908149 := by decide +kernel

theorem block1586 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    983198253059427 1012332433378824 1042329919201707 := by decide +kernel

theorem block1580 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    619721480749307293568 621939019103219102583 624494639748725079151 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([338423816388645059854, 15803454257934430665, 2369262760786169191, 329050200529406519, 26714162042759203, 983198253059427] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1581.1
    · exact block1582.1
    · exact block1583.1
    · exact block1584.1
    · exact block1585.1
    · exact block1586.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([334462635475469545715, 16036023157977145538, 2440577189661461576, 340533949405518463, 27724423390125488, 1012332433378824] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1581.2.1
    · exact block1582.2.1
    · exact block1583.2.1
    · exact block1584.2.1
    · exact block1585.2.1
    · exact block1586.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([330614189737710062647, 16278003844334453268, 2514260254279385976, 352435054439599228, 28773031048908149, 1042329919201707] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1581.2.2
    · exact block1582.2.2
    · exact block1583.2.2
    · exact block1584.2.2
    · exact block1585.2.2
    · exact block1586.2.2


theorem block1587 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    46726266238897584315 47997892272741120110 49311331336116641065 := by decide +kernel

theorem block1588 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    4904571523460086069 5051227196375370406 5202489903136734553 := by decide +kernel

theorem block1589 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    300014370238883666 308525913356623855 317282985780012164 := by decide +kernel

theorem block1590 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    5735516609758863 5827184152161748 5920842641048504 := by decide +kernel

theorem block1591 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    978719055698631 950615709022406 923319333549824 := by decide +kernel

theorem block1557 : Check 10 6 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    33295552456879362671599 33617218826490300857287 33997163546339425565231 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([22197419963734235824923, 619721480749307293568, 46726266238897584315, 4904571523460086069, 300014370238883666, 5735516609758863, 978719055698631] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1558.1
    · exact block1580.1
    · exact block1587.1
    · exact block1588.1
    · exact block1589.1
    · exact block1590.1
    · exact block1591.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([22390654831498962939931, 621939019103219102583, 47997892272741120110, 5051227196375370406, 308525913356623855, 5827184152161748, 950615709022406] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1558.2.1
    · exact block1580.2.1
    · exact block1587.2.1
    · exact block1588.2.1
    · exact block1589.2.1
    · exact block1590.2.1
    · exact block1591.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([22634805793874217202175, 624494639748725079151, 49311331336116641065, 5202489903136734553, 317282985780012164, 5920842641048504, 923319333549824] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1558.2.2
    · exact block1580.2.2
    · exact block1587.2.2
    · exact block1588.2.2
    · exact block1589.2.2
    · exact block1590.2.2
    · exact block1591.2.2


theorem block1594 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    266221249538395369629 264237631504410992782 262334014711914789898 := by decide +kernel

theorem block1595 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15844976315399522515 16152194322204229340 16469482628306922308 := by decide +kernel

theorem block1596 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2514293885833712246 2587384411567780525 2662787557066228423 := by decide +kernel

theorem block1597 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    306866719257041690 316939040998874066 327352084722853837 := by decide +kernel

theorem block1598 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    20894153135558161 21592104223828195 22313461270395406 := by decide +kernel

theorem block1599 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    471771507198340 481411799525653 491249083902588 := by decide +kernel

theorem block1593 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    551478734605377419579 556352847984565508958 561529306927777972154 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([266221249538395369629, 15844976315399522515, 2514293885833712246, 306866719257041690, 20894153135558161, 471771507198340] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1594.1
    · exact block1595.1
    · exact block1596.1
    · exact block1597.1
    · exact block1598.1
    · exact block1599.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([264237631504410992782, 16152194322204229340, 2587384411567780525, 316939040998874066, 21592104223828195, 481411799525653] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1594.2.1
    · exact block1595.2.1
    · exact block1596.2.1
    · exact block1597.2.1
    · exact block1598.2.1
    · exact block1599.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([262334014711914789898, 16469482628306922308, 2662787557066228423, 327352084722853837, 22313461270395406, 491249083902588] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1594.2.2
    · exact block1595.2.2
    · exact block1596.2.2
    · exact block1597.2.2
    · exact block1598.2.2
    · exact block1599.2.2


theorem block1600 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    46698036723831902830 47938995127722550076 49217493583122757097 := by decide +kernel

theorem block1601 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    4417582040643042483 4538448611756902708 4662766707583855579 := by decide +kernel

theorem block1602 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    217941258057360784 223258124461833623 228708538135327681 := by decide +kernel

theorem block1603 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    4255652514989512 4213850963607146 4173991686156933 := by decide +kernel

theorem block1604 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    2325871066942073 2223724318074859 2126063612502324 := by decide +kernel

theorem block1592 : Check 10 5 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    1213012564189348317215 1235549660944280775046 1258913547483678609772 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([551478734605377419579, 46698036723831902830, 4417582040643042483, 217941258057360784, 4255652514989512, 2325871066942073] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1593.1
    · exact block1600.1
    · exact block1601.1
    · exact block1602.1
    · exact block1603.1
    · exact block1604.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([556352847984565508958, 47938995127722550076, 4538448611756902708, 223258124461833623, 4213850963607146, 2223724318074859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1593.2.1
    · exact block1600.2.1
    · exact block1601.2.1
    · exact block1602.2.1
    · exact block1603.2.1
    · exact block1604.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([561529306927777972154, 49217493583122757097, 4662766707583855579, 228708538135327681, 4173991686156933, 2126063612502324] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1593.2.2
    · exact block1600.2.2
    · exact block1601.2.2
    · exact block1602.2.2
    · exact block1603.2.2
    · exact block1604.2.2


theorem block1605 : Check 10 4 (many cos30 30 11 2 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    79212674398048842608 81143596670793494970 83127036589820021701 := by decide +kernel

theorem block1606 : Check 10 3 (many cos30 30 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    3851983122129654282 3904943875769618398 3960481238643343014 := by decide +kernel

theorem block1607 : Check 10 2 (many cos30 30 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    283346893258503828 268827452583383569 255359910472058051 := by decide +kernel

theorem block1608 : Check 10 1 (many cos30 30 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    97815275382837721 89583362389593825 82120867343294519 := by decide +kernel

theorem block1609 : Check 10 0 (many cos30 30 11 6 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    23129068343962436 20076915656377849 17427530425302661 := by decide +kernel

theorem block1556 : Check 11 6 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    53309045038204777076835 54020225094993241053015 54803594256706130916987 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 6 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([33295552456879362671599, 1213012564189348317215, 79212674398048842608, 3851983122129654282, 283346893258503828, 97815275382837721, 23129068343962436] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1557.1
    · exact block1592.1
    · exact block1605.1
    · exact block1606.1
    · exact block1607.1
    · exact block1608.1
    · exact block1609.1
  · refine merge cos30 30 (charge 832 3 2) 10 6 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([33617218826490300857287, 1235549660944280775046, 81143596670793494970, 3904943875769618398, 268827452583383569, 89583362389593825, 20076915656377849] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1557.2.1
    · exact block1592.2.1
    · exact block1605.2.1
    · exact block1606.2.1
    · exact block1607.2.1
    · exact block1608.2.1
    · exact block1609.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 6 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([33997163546339425565231, 1258913547483678609772, 83127036589820021701, 3960481238643343014, 255359910472058051, 82120867343294519, 17427530425302661] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1557.2.2
    · exact block1592.2.2
    · exact block1605.2.2
    · exact block1606.2.2
    · exact block1607.2.2
    · exact block1608.2.2
    · exact block1609.2.2


theorem block1613 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    220093969779695840141 219216611098667034271 218401423174547938898 := by decide +kernel

theorem block1614 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15610097670548443522 15933897183812959621 16267196969701482451 := by decide +kernel

theorem block1615 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2434313607448132305 2500768655382624703 2569178645042644325 := by decide +kernel

theorem block1616 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    264472517657938734 272386016732901498 280541797022694323 := by decide +kernel

theorem block1617 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    14864039219957187 15286085828612974 15720210544108194 := by decide +kernel

theorem block1618 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    135338145685231 136812436434287 138302787202503 := by decide +kernel

theorem block1612 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    495918746153999168633 501604475354988673545 507545924967803217864 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([220093969779695840141, 15610097670548443522, 2434313607448132305, 264472517657938734, 14864039219957187, 135338145685231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1613.1
    · exact block1614.1
    · exact block1615.1
    · exact block1616.1
    · exact block1617.1
    · exact block1618.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([219216611098667034271, 15933897183812959621, 2500768655382624703, 272386016732901498, 15286085828612974, 136812436434287] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1613.2.1
    · exact block1614.2.1
    · exact block1615.2.1
    · exact block1616.2.1
    · exact block1617.2.1
    · exact block1618.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([218401423174547938898, 16267196969701482451, 2569178645042644325, 280541797022694323, 15720210544108194, 138302787202503] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1613.2.2
    · exact block1614.2.2
    · exact block1615.2.2
    · exact block1616.2.2
    · exact block1617.2.2
    · exact block1618.2.2


theorem block1619 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    43389057222125696522 44464979194411569265 45570492232159214046 := by decide +kernel

theorem block1620 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    3656833819813811746 3745877349905803328 3837177457582326079 := by decide +kernel

theorem block1621 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    145874595168920619 148647000182222747 151482895598581386 := by decide +kernel

theorem block1622 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    7007811051687577 6770589957058965 6542380761533002 := by decide +kernel

theorem block1623 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    4157619584620845 3915333752646901 3687167159622199 := by decide +kernel

theorem block1611 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    1088446307492165126413 1108648059186563737107 1129497957050605462892 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([495918746153999168633, 43389057222125696522, 3656833819813811746, 145874595168920619, 7007811051687577, 4157619584620845] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1612.1
    · exact block1619.1
    · exact block1620.1
    · exact block1621.1
    · exact block1622.1
    · exact block1623.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([501604475354988673545, 44464979194411569265, 3745877349905803328, 148647000182222747, 6770589957058965, 3915333752646901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1612.2.1
    · exact block1619.2.1
    · exact block1620.2.1
    · exact block1621.2.1
    · exact block1622.2.1
    · exact block1623.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([507545924967803217864, 45570492232159214046, 3837177457582326079, 151482895598581386, 6542380761533002, 3687167159622199] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1612.2.2
    · exact block1619.2.2
    · exact block1620.2.2
    · exact block1621.2.2
    · exact block1622.2.2
    · exact block1623.2.2


theorem block1624 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    66871613018698407830 68281306484618114748 69728038598320509020 := by decide +kernel

theorem block1625 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    3199834352620682019 3196183143503361743 3196080823724623618 := by decide +kernel

theorem block1626 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    451324561222664184 421622587249339579 394292028954754644 := by decide +kernel

theorem block1627 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    145501722736841709 131545310739818629 119067292787023412 := by decide +kernel

theorem block1628 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    30090640943486931 25606243838363533 21790154777399355 := by decide +kernel

theorem block1610 : Check 11 5 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    1933864815010928538705 1964381281414839644003 1996387606675014521652 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([1088446307492165126413, 66871613018698407830, 3199834352620682019, 451324561222664184, 145501722736841709, 30090640943486931] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1611.1
    · exact block1624.1
    · exact block1625.1
    · exact block1626.1
    · exact block1627.1
    · exact block1628.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([1108648059186563737107, 68281306484618114748, 3196183143503361743, 421622587249339579, 131545310739818629, 25606243838363533] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1611.2.1
    · exact block1624.2.1
    · exact block1625.2.1
    · exact block1626.2.1
    · exact block1627.2.1
    · exact block1628.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([1129497957050605462892, 69728038598320509020, 3196080823724623618, 394292028954754644, 119067292787023412, 21790154777399355] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1611.2.2
    · exact block1624.2.2
    · exact block1625.2.2
    · exact block1626.2.2
    · exact block1627.2.2
    · exact block1628.2.2


theorem block1629 : Check 11 4 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    104609840446670217851 102736029150698239694 101168831948683969842 := by decide +kernel

theorem block1630 : Check 11 3 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    14575164864948146395 13318244363786803827 12202418664016933507 := by decide +kernel

theorem block1631 : Check 11 2 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    3479894748416664279 3065535622618946441 2708416023697313989 := by decide +kernel

theorem block1632 : Check 11 1 (many cos30 30 12 6 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    632004762508797980 527270015185742665 441170816956209716 := by decide +kernel

theorem block1633 : Check 11 0 (many cos30 30 12 7 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    84951594659010056 64810057208499213 49443963144292171 := by decide +kernel

theorem block1412 : Check 12 7 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    4846310950821331159894273 5307713741308248305302422 5897978456666748865648907 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 7 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([3897454326967451367410187, 53309045038204777076835, 1933864815010928538705, 104609840446670217851, 14575164864948146395, 3479894748416664279, 632004762508797980, 84951594659010056] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1413.1
    · exact block1556.1
    · exact block1610.1
    · exact block1629.1
    · exact block1630.1
    · exact block1631.1
    · exact block1632.1
    · exact block1633.1
  · refine merge cos30 30 (charge 832 3 2) 11 7 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([4347893704741054450584984, 54020225094993241053015, 1964381281414839644003, 102736029150698239694, 13318244363786803827, 3065535622618946441, 527270015185742665, 64810057208499213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1413.2.1
    · exact block1556.2.1
    · exact block1610.2.1
    · exact block1629.2.1
    · exact block1630.2.1
    · exact block1631.2.1
    · exact block1632.2.1
    · exact block1633.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 7 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([4925846921793477372321377, 54803594256706130916987, 1996387606675014521652, 101168831948683969842, 12202418664016933507, 2708416023697313989, 441170816956209716, 49443963144292171] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1413.2.2
    · exact block1556.2.2
    · exact block1610.2.2
    · exact block1629.2.2
    · exact block1630.2.2
    · exact block1631.2.2
    · exact block1632.2.2
    · exact block1633.2.2


theorem block1640 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    5811496444710658933943 6162261156386306445401 6546781592795362232931 := by decide +kernel

theorem block1641 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    168455164973373835303 166250524384874835539 164164481189333912739 := by decide +kernel

theorem block1642 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    15600730042938877872 15241343295950389276 14890405840490892517 := by decide +kernel

theorem block1643 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    1069317213973976700 1046802155701091643 1024767292826765540 := by decide +kernel

theorem block1644 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    35215271274121398 34673460874110160 34140383096567923 := by decide +kernel

theorem block1645 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    553081934119736 557490804412906 561956789938370 := by decide +kernel

theorem block1646 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))))
    380448396034568 387422498215923 394524444545770 := by decide +kernel

theorem block1639 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    8948675186737800239083 9247689855558122026733 9582469321560400621059 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([5811496444710658933943, 168455164973373835303, 15600730042938877872, 1069317213973976700, 35215271274121398, 553081934119736, 380448396034568] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1640.1
    · exact block1641.1
    · exact block1642.1
    · exact block1643.1
    · exact block1644.1
    · exact block1645.1
    · exact block1646.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([6162261156386306445401, 166250524384874835539, 15241343295950389276, 1046802155701091643, 34673460874110160, 557490804412906, 387422498215923] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1640.2.1
    · exact block1641.2.1
    · exact block1642.2.1
    · exact block1643.2.1
    · exact block1644.2.1
    · exact block1645.2.1
    · exact block1646.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
      (fun i => ([6546781592795362232931, 164164481189333912739, 14890405840490892517, 1024767292826765540, 34140383096567923, 561956789938370, 394524444545770] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1640.2.2
    · exact block1641.2.2
    · exact block1642.2.2
    · exact block1643.2.2
    · exact block1644.2.2
    · exact block1645.2.2
    · exact block1646.2.2


theorem block1647 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    315039436124495903426 309178954795809337623 303468833746219918682 := by decide +kernel

theorem block1648 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    14962887281662868975 14704990314180812883 14451942602243075909 := by decide +kernel

theorem block1649 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    438689615499700874 438168284623138833 437760895645531713 := by decide +kernel

theorem block1650 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    65109364355884918 66720844608056451 68377203193293856 := by decide +kernel

theorem block1651 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    15982329156475493 16519287719090839 17075169447030867 := by decide +kernel

theorem block1652 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))))
    2271184705406780 2374250814926404 2481994053041612 := by decide +kernel

theorem block1638 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    13715952206076077067431 13929580315498539343653 14181101434872524388935 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([8948675186737800239083, 315039436124495903426, 14962887281662868975, 438689615499700874, 65109364355884918, 15982329156475493, 2271184705406780] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1639.1
    · exact block1647.1
    · exact block1648.1
    · exact block1649.1
    · exact block1650.1
    · exact block1651.1
    · exact block1652.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([9247689855558122026733, 309178954795809337623, 14704990314180812883, 438168284623138833, 66720844608056451, 16519287719090839, 2374250814926404] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1639.2.1
    · exact block1647.2.1
    · exact block1648.2.1
    · exact block1649.2.1
    · exact block1650.2.1
    · exact block1651.2.1
    · exact block1652.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
      (fun i => ([9582469321560400621059, 303468833746219918682, 14451942602243075909, 437760895645531713, 68377203193293856, 17075169447030867, 2481994053041612] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1639.2.2
    · exact block1647.2.2
    · exact block1648.2.2
    · exact block1649.2.2
    · exact block1650.2.2
    · exact block1651.2.2
    · exact block1652.2.2


theorem block1653 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    379741276664694121768 374472186306108412318 369336467071868548421 := by decide +kernel

theorem block1654 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15171207274700712259 15309844123092695033 15456025872461297337 := by decide +kernel

theorem block1655 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2011285653229483588 2069472907722453345 2129539158686830812 := by decide +kernel

theorem block1656 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    298755623717249738 308863903949341312 319330536743271140 := by decide +kernel

theorem block1657 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    26035998612316806 27009493590711884 28019560499548416 := by decide +kernel

theorem block1658 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1073706285436169 1106976439685598 1141277511960558 := by decide +kernel

theorem block1637 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    19581694645679139316955 19752336870002393003529 19963318983667581585311 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([13715952206076077067431, 379741276664694121768, 15171207274700712259, 2011285653229483588, 298755623717249738, 26035998612316806, 1073706285436169] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1638.1
    · exact block1653.1
    · exact block1654.1
    · exact block1655.1
    · exact block1656.1
    · exact block1657.1
    · exact block1658.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([13929580315498539343653, 374472186306108412318, 15309844123092695033, 2069472907722453345, 308863903949341312, 27009493590711884, 1106976439685598] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1638.2.1
    · exact block1653.2.1
    · exact block1654.2.1
    · exact block1655.2.1
    · exact block1656.2.1
    · exact block1657.2.1
    · exact block1658.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([14181101434872524388935, 369336467071868548421, 15456025872461297337, 2129539158686830812, 319330536743271140, 28019560499548416, 1141277511960558] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1638.2.2
    · exact block1653.2.2
    · exact block1654.2.2
    · exact block1655.2.2
    · exact block1656.2.2
    · exact block1657.2.2
    · exact block1658.2.2


theorem block1660 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    291608381169034192345 288801902929232086602 286083986037881012403 := by decide +kernel

theorem block1661 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15084798332198090709 15336872553022756576 15597785239248877504 := by decide +kernel

theorem block1662 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2318519353439122346 2385184288759367590 2453946343428283748 := by decide +kernel

theorem block1663 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    298394636351912237 308151094998853059 318237641405719067 := by decide +kernel

theorem block1664 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    21646607583156209 22382134126400600 23142742147159258 := by decide +kernel

theorem block1665 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    578784674872725 591898847634002 605310162898664 := by decide +kernel

theorem block1659 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    560818959252981396155 564039599102978936746 567549492776944160611 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([291608381169034192345, 15084798332198090709, 2318519353439122346, 298394636351912237, 21646607583156209, 578784674872725] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1660.1
    · exact block1661.1
    · exact block1662.1
    · exact block1663.1
    · exact block1664.1
    · exact block1665.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([288801902929232086602, 15336872553022756576, 2385184288759367590, 308151094998853059, 22382134126400600, 591898847634002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1660.2.1
    · exact block1661.2.1
    · exact block1662.2.1
    · exact block1663.2.1
    · exact block1664.2.1
    · exact block1665.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([286083986037881012403, 15597785239248877504, 2453946343428283748, 318237641405719067, 23142742147159258, 605310162898664] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1660.2.2
    · exact block1661.2.2
    · exact block1662.2.2
    · exact block1663.2.2
    · exact block1664.2.2
    · exact block1665.2.2


theorem block1666 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    43989670251839112355 45133069551608385344 46311282770005442744 := by decide +kernel

theorem block1667 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    4303803151504327898 4421822269111316930 4543227749140251815 := by decide +kernel

theorem block1668 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    227659585528862713 233327935639239359 239140608420621497 := by decide +kernel

theorem block1669 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    4089533292176901 4083368933849615 4078535134926116 := by decide +kernel

theorem block1670 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    1873238818913830 1799238138141577 1728160790315163 := by decide +kernel

theorem block1636 : Check 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    29695054254269390777027 29993185658022011707089 30337793730111113511667 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([19581694645679139316955, 560818959252981396155, 43989670251839112355, 4303803151504327898, 227659585528862713, 4089533292176901, 1873238818913830] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1637.1
    · exact block1659.1
    · exact block1666.1
    · exact block1667.1
    · exact block1668.1
    · exact block1669.1
    · exact block1670.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([19752336870002393003529, 564039599102978936746, 45133069551608385344, 4421822269111316930, 233327935639239359, 4083368933849615, 1799238138141577] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1637.2.1
    · exact block1659.2.1
    · exact block1666.2.1
    · exact block1667.2.1
    · exact block1668.2.1
    · exact block1669.2.1
    · exact block1670.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([19963318983667581585311, 567549492776944160611, 46311282770005442744, 4543227749140251815, 239140608420621497, 4078535134926116, 1728160790315163] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1637.2.2
    · exact block1659.2.2
    · exact block1666.2.2
    · exact block1667.2.2
    · exact block1668.2.2
    · exact block1669.2.2
    · exact block1670.2.2


theorem block1673 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    230848100855657790911 229640043315427707390 228496901688043367837 := by decide +kernel

theorem block1674 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15277569790738984723 15583476252969327121 15898544215817870642 := by decide +kernel

theorem block1675 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2386376951207173740 2451785454465204093 2519130707656572647 := by decide +kernel

theorem block1676 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    267456274655370829 275539735219217561 283873623053093551 := by decide +kernel

theorem block1677 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    15749230133807535 16208241770190574 16680721980654147 := by decide +kernel

theorem block1678 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    184270167945905 186614547416570 188988753283790 := by decide +kernel

theorem block1672 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    501741213839843125821 506892033848399123360 512297967395289877257 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([230848100855657790911, 15277569790738984723, 2386376951207173740, 267456274655370829, 15749230133807535, 184270167945905] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1673.1
    · exact block1674.1
    · exact block1675.1
    · exact block1676.1
    · exact block1677.1
    · exact block1678.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([229640043315427707390, 15583476252969327121, 2451785454465204093, 275539735219217561, 16208241770190574, 186614547416570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1673.2.1
    · exact block1674.2.1
    · exact block1675.2.1
    · exact block1676.2.1
    · exact block1677.2.1
    · exact block1678.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([228496901688043367837, 15898544215817870642, 2519130707656572647, 283873623053093551, 16680721980654147, 188988753283790] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1673.2.2
    · exact block1674.2.2
    · exact block1675.2.2
    · exact block1676.2.2
    · exact block1677.2.2
    · exact block1678.2.2


theorem block1679 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    42910477401089228141 43977491823785199298 45074187531920894608 := by decide +kernel

theorem block1680 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    3712958981125686811 3804630182855294539 3898658365322042349 := by decide +kernel

theorem block1681 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    154892624054068051 157993161608091133 161164054793369073 := by decide +kernel

theorem block1682 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    6053710918889472 5868351691915465 5689676473582076 := by decide +kernel

theorem block1683 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    3727808906474192 3521777511867804 3327133218003016 := by decide +kernel

theorem block1671 : Check 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    1092359343778606655655 1112073777344843195468 1132440944091712705729 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([501741213839843125821, 42910477401089228141, 3712958981125686811, 154892624054068051, 6053710918889472, 3727808906474192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1672.1
    · exact block1679.1
    · exact block1680.1
    · exact block1681.1
    · exact block1682.1
    · exact block1683.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([506892033848399123360, 43977491823785199298, 3804630182855294539, 157993161608091133, 5868351691915465, 3521777511867804] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1672.2.1
    · exact block1679.2.1
    · exact block1680.2.1
    · exact block1681.2.1
    · exact block1682.2.1
    · exact block1683.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([512297967395289877257, 45074187531920894608, 3898658365322042349, 161164054793369073, 5689676473582076, 3327133218003016] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1672.2.2
    · exact block1679.2.2
    · exact block1680.2.2
    · exact block1681.2.2
    · exact block1682.2.2
    · exact block1683.2.2


theorem block1684 : Check 10 4 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    67349852379598580368 68799002336374844305 70285866824605098182 := by decide +kernel

theorem block1685 : Check 10 3 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    3209965483818367362 3216474064224825443 3226106476448952556 := by decide +kernel

theorem block1686 : Check 10 2 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    407933018287378289 382062836435668858 358207242277425014 := by decide +kernel

theorem block1687 : Check 10 1 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    134489602147099589 121942219949128473 110689501015032336 := by decide +kernel

theorem block1688 : Check 10 0 (many cos30 30 11 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    28487219089935489 24347446900298035 20809267787471312 := by decide +kernel

theorem block1635 : Check 11 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    47483501109822494026631 48097313200195005048861 48768968020399670656135 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([29695054254269390777027, 1092359343778606655655, 67349852379598580368, 3209965483818367362, 407933018287378289, 134489602147099589, 28487219089935489] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1636.1
    · exact block1671.1
    · exact block1684.1
    · exact block1685.1
    · exact block1686.1
    · exact block1687.1
    · exact block1688.1
  · refine merge cos30 30 (charge 832 3 2) 10 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([29993185658022011707089, 1112073777344843195468, 68799002336374844305, 3216474064224825443, 382062836435668858, 121942219949128473, 24347446900298035] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1636.2.1
    · exact block1671.2.1
    · exact block1684.2.1
    · exact block1685.2.1
    · exact block1686.2.1
    · exact block1687.2.1
    · exact block1688.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 6 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([30337793730111113511667, 1132440944091712705729, 70285866824605098182, 3226106476448952556, 358207242277425014, 110689501015032336, 20809267787471312] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1636.2.2
    · exact block1671.2.2
    · exact block1684.2.2
    · exact block1685.2.2
    · exact block1686.2.2
    · exact block1687.2.2
    · exact block1688.2.2


theorem block1692 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    192210630461186095588 191843803510023193279 191528199939177194515 := by decide +kernel

theorem block1693 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    14905881725200789238 15211289811761967849 15524952636124371850 := by decide +kernel

theorem block1694 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    2234619585499226218 2291323485080782327 2349566738026275108 := by decide +kernel

theorem block1695 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    220116035814880191 226059353576721855 232166194970318879 := by decide +kernel

theorem block1696 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    10156410084601164 10399467894050458 10648420083303611 := by decide +kernel

theorem block1697 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    7670854126977 7690666013411 7710529068963 := by decide +kernel

theorem block1691 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    449076272272453608352 454526592849848379041 460185811762691923351 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([192210630461186095588, 14905881725200789238, 2234619585499226218, 220116035814880191, 10156410084601164, 7670854126977] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1692.1
    · exact block1693.1
    · exact block1694.1
    · exact block1695.1
    · exact block1696.1
    · exact block1697.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([191843803510023193279, 15211289811761967849, 2291323485080782327, 226059353576721855, 10399467894050458, 7690666013411] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1692.2.1
    · exact block1693.2.1
    · exact block1694.2.1
    · exact block1695.2.1
    · exact block1696.2.1
    · exact block1697.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([191528199939177194515, 15524952636124371850, 2349566738026275108, 232166194970318879, 10648420083303611, 7710529068963] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1692.2.2
    · exact block1693.2.2
    · exact block1694.2.2
    · exact block1695.2.2
    · exact block1696.2.2
    · exact block1697.2.2


theorem block1698 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    38637620789973091434 39518753662986656721 40421924321545921024 := by decide +kernel

theorem block1699 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    2924418092910759776 2987244522721948736 3051485256932475487 := by decide +kernel

theorem block1700 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    101567837748669984 102664136053067449 103799178148532214 := by decide +kernel

theorem block1701 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    12896912047199550 12345471907792563 11819729872452471 := by decide +kernel

theorem block1702 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    6082565929589942 5656516060391332 5260308611833181 := by decide +kernel

theorem block1690 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    961781025982031354596 978585687539394219275 995882307772707589663 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([449076272272453608352, 38637620789973091434, 2924418092910759776, 101567837748669984, 12896912047199550, 6082565929589942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1691.1
    · exact block1698.1
    · exact block1699.1
    · exact block1700.1
    · exact block1701.1
    · exact block1702.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([454526592849848379041, 39518753662986656721, 2987244522721948736, 102664136053067449, 12345471907792563, 5656516060391332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1691.2.1
    · exact block1698.2.1
    · exact block1699.2.1
    · exact block1700.2.1
    · exact block1701.2.1
    · exact block1702.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([460185811762691923351, 40421924321545921024, 3051485256932475487, 103799178148532214, 11819729872452471, 5260308611833181] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1691.2.2
    · exact block1698.2.2
    · exact block1699.2.2
    · exact block1700.2.2
    · exact block1701.2.2
    · exact block1702.2.2


theorem block1703 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    55345586506996190794 56292060174943035930 57266567418055152683 := by decide +kernel

theorem block1704 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    3022692907479874173 2961585083078025381 2906555143890346555 := by decide +kernel

theorem block1705 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    665001013342193287 616062315397125152 571387865131958973 := by decide +kernel

theorem block1706 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    192736413563420043 172359250981246164 154345804332373106 := by decide +kernel

theorem block1707 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    36384535452270287 30469600854622992 25516241026573640 := by decide +kernel

theorem block1689 : Check 11 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    1705927906638109945040 1724018445149563234839 1743685400978869901493 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([961781025982031354596, 55345586506996190794, 3022692907479874173, 665001013342193287, 192736413563420043, 36384535452270287] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1690.1
    · exact block1703.1
    · exact block1704.1
    · exact block1705.1
    · exact block1706.1
    · exact block1707.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([978585687539394219275, 56292060174943035930, 2961585083078025381, 616062315397125152, 172359250981246164, 30469600854622992] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1690.2.1
    · exact block1703.2.1
    · exact block1704.2.1
    · exact block1705.2.1
    · exact block1706.2.1
    · exact block1707.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([995882307772707589663, 57266567418055152683, 2906555143890346555, 571387865131958973, 154345804332373106, 25516241026573640] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1690.2.2
    · exact block1703.2.2
    · exact block1704.2.2
    · exact block1705.2.2
    · exact block1706.2.2
    · exact block1707.2.2


theorem block1708 : Check 11 4 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    108237489642718442943 104144825592608954239 100542254527498419857 := by decide +kernel

theorem block1709 : Check 11 3 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    19555080085530526148 17694921844009806132 16055210095168760213 := by decide +kernel

theorem block1710 : Check 11 2 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    4462190301008921592 3894832562520884104 3410812364246111166 := by decide +kernel

theorem block1711 : Check 11 1 (many cos30 30 12 5 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    756176041218030968 622183790914956994 513551220335475907 := by decide +kernel

theorem block1712 : Check 11 0 (many cos30 30 12 6 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    96930651057209161 72605968107175655 54385548299565807 := by decide +kernel

theorem block1634 : Check 12 6 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    78800013215551468641611 78924277457407413272117 79215239195837666565183 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 6 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([47483501109822494026631, 1705927906638109945040, 108237489642718442943, 19555080085530526148, 4462190301008921592, 756176041218030968, 96930651057209161] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1635.1
    · exact block1689.1
    · exact block1708.1
    · exact block1709.1
    · exact block1710.1
    · exact block1711.1
    · exact block1712.1
  · refine merge cos30 30 (charge 832 3 2) 11 6 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([48097313200195005048861, 1724018445149563234839, 104144825592608954239, 17694921844009806132, 3894832562520884104, 622183790914956994, 72605968107175655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1635.2.1
    · exact block1689.2.1
    · exact block1708.2.1
    · exact block1709.2.1
    · exact block1710.2.1
    · exact block1711.2.1
    · exact block1712.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 6 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([48768968020399670656135, 1743685400978869901493, 100542254527498419857, 16055210095168760213, 3410812364246111166, 513551220335475907, 54385548299565807] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1635.2.2
    · exact block1689.2.2
    · exact block1708.2.2
    · exact block1709.2.2
    · exact block1710.2.2
    · exact block1711.2.2
    · exact block1712.2.2


theorem block1717 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    168438793651657453117 168416220999121464627 168435618826608493735 := by decide +kernel

theorem block1718 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    13976689901110087330 14252498200352970177 14535145858981230868 := by decide +kernel

theorem block1719 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    1985200886464524803 2031353532500317795 2078646139189267115 := by decide +kernel

theorem block1720 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    174512235902891658 178677511186146714 182943813851077150 := by decide +kernel

theorem block1721 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    6173229139050070 6293276644518353 6415696021123291 := by decide +kernel

theorem block1722 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))))
    44056385810785 43784892822225 43515072881543 := by decide +kernel

theorem block1716 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    402069975129040601897 406994408445687394757 412083076256099731671 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([168438793651657453117, 13976689901110087330, 1985200886464524803, 174512235902891658, 6173229139050070, 44056385810785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1717.1
    · exact block1718.1
    · exact block1719.1
    · exact block1720.1
    · exact block1721.1
    · exact block1722.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([168416220999121464627, 14252498200352970177, 2031353532500317795, 178677511186146714, 6293276644518353, 43784892822225] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1717.2.1
    · exact block1718.2.1
    · exact block1719.2.1
    · exact block1720.2.1
    · exact block1721.2.1
    · exact block1722.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
      (fun i => ([168435618826608493735, 14535145858981230868, 2078646139189267115, 182943813851077150, 6415696021123291, 43515072881543] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1717.2.2
    · exact block1718.2.2
    · exact block1719.2.2
    · exact block1720.2.2
    · exact block1721.2.2
    · exact block1722.2.2


theorem block1723 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    33287905237777216030 33975104591439117733 34677751083178071890 := by decide +kernel

theorem block1724 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    2228365715767225371 2269100411122235475 2310655906582023810 := by decide +kernel

theorem block1725 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    79769285613061452 79338508929499784 78958837292631709 := by decide +kernel

theorem block1726 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    22703435398614044 21575388058281535 20509662138418457 := by decide +kernel

theorem block1727 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))))
    8464993929938965 7770068297654768 7132191924756050 := by decide +kernel

theorem block1715 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    832552353624193863597 845831224749515449183 859472533447237609851 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([402069975129040601897, 33287905237777216030, 2228365715767225371, 79769285613061452, 22703435398614044, 8464993929938965] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1716.1
    · exact block1723.1
    · exact block1724.1
    · exact block1725.1
    · exact block1726.1
    · exact block1727.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([406994408445687394757, 33975104591439117733, 2269100411122235475, 79338508929499784, 21575388058281535, 7770068297654768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1716.2.1
    · exact block1723.2.1
    · exact block1724.2.1
    · exact block1725.2.1
    · exact block1726.2.1
    · exact block1727.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
      (fun i => ([412083076256099731671, 34677751083178071890, 2310655906582023810, 78958837292631709, 20509662138418457, 7132191924756050] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1716.2.2
    · exact block1723.2.2
    · exact block1724.2.2
    · exact block1725.2.2
    · exact block1726.2.2
    · exact block1727.2.2


theorem block1728 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    45242992670497630101 45743722163589985234 46270472505162907430 := by decide +kernel

theorem block1729 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    3370255436842106661 3232045764306948745 3105061644802446403 := by decide +kernel

theorem block1730 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    962693490319983332 885314220367012696 815269225457914284 := by decide +kernel

theorem block1731 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    249142257884014172 220246924692152221 195002555401563389 := by decide +kernel

theorem block1732 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))))
    43450657466788332 35794604913418692 29487557049903525 := by decide +kernel

theorem block1714 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    1518129778698111457991 1522140595919655842827 1528145068585319666911 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([832552353624193863597, 45242992670497630101, 3370255436842106661, 962693490319983332, 249142257884014172, 43450657466788332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1715.1
    · exact block1728.1
    · exact block1729.1
    · exact block1730.1
    · exact block1731.1
    · exact block1732.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([845831224749515449183, 45743722163589985234, 3232045764306948745, 885314220367012696, 220246924692152221, 35794604913418692] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1715.2.1
    · exact block1728.2.1
    · exact block1729.2.1
    · exact block1730.2.1
    · exact block1731.2.1
    · exact block1732.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
      (fun i => ([859472533447237609851, 46270472505162907430, 3105061644802446403, 815269225457914284, 195002555401563389, 29487557049903525] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1715.2.2
    · exact block1728.2.2
    · exact block1729.2.2
    · exact block1730.2.2
    · exact block1731.2.2
    · exact block1732.2.2


theorem block1733 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    122858936345096058723 115796811289246271206 109522499953252333765 := by decide +kernel

theorem block1734 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    26253197995077771644 23567628730308569063 21218578883897388485 := by decide +kernel

theorem block1735 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    5629436821157543612 4866059256847609349 4221631500090669677 := by decide +kernel

theorem block1736 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    895574219371334089 726421651144855941 591225504745801928 := by decide +kernel

theorem block1737 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    109923875385461930 80819968970561094 59421734918803048 := by decide +kernel

theorem block1713 : Check 12 5 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    4322365509206827908821 4072798569670916495615 3859043279378057969897 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([1518129778698111457991, 122858936345096058723, 26253197995077771644, 5629436821157543612, 895574219371334089, 109923875385461930] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1714.1
    · exact block1733.1
    · exact block1734.1
    · exact block1735.1
    · exact block1736.1
    · exact block1737.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([1522140595919655842827, 115796811289246271206, 23567628730308569063, 4866059256847609349, 726421651144855941, 80819968970561094] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1714.2.1
    · exact block1733.2.1
    · exact block1734.2.1
    · exact block1735.2.1
    · exact block1736.2.1
    · exact block1737.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([1528145068585319666911, 109522499953252333765, 21218578883897388485, 4221631500090669677, 591225504745801928, 59421734918803048] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1714.2.2
    · exact block1733.2.2
    · exact block1734.2.2
    · exact block1735.2.2
    · exact block1736.2.2
    · exact block1737.2.2


theorem block1739 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    151234539567850955783 140102277881041018064 130220450388791326696 := by decide +kernel

theorem block1740 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    34920335725952613425 31121674766851258799 27825829188790086308 := by decide +kernel

theorem block1741 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    6998471936695338355 5987658359656440219 5143577832928717170 := by decide +kernel

theorem block1742 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    1051052334034974351 840080528127198742 673910265587695775 := by decide +kernel

theorem block1743 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start))))
    123963760913628946 89437170139916314 64526982270323356 := by decide +kernel

theorem block1738 : Check 12 4 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    634177646719897226071 561093048269914674480 498870512104532667736 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([151234539567850955783, 34920335725952613425, 6998471936695338355, 1051052334034974351, 123963760913628946] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1739.1
    · exact block1740.1
    · exact block1741.1
    · exact block1742.1
    · exact block1743.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([140102277881041018064, 31121674766851258799, 5987658359656440219, 840080528127198742, 89437170139916314] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1739.2.1
    · exact block1740.2.1
    · exact block1741.2.1
    · exact block1742.2.1
    · exact block1743.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 1 start)))
      (fun i => ([130220450388791326696, 27825829188790086308, 5143577832928717170, 673910265587695775, 64526982270323356] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1739.2.2
    · exact block1740.2.2
    · exact block1741.2.2
    · exact block1742.2.2
    · exact block1743.2.2


theorem block1744 : Check 12 3 (many cos30 30 13 4 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    113134767037797260088 96496173427863736962 82768220208844434045 := by decide +kernel

theorem block1745 : Check 12 2 (many cos30 30 13 5 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    16686626947847734962 13527365857439864808 11038180578560651103 := by decide +kernel

theorem block1746 : Check 12 1 (many cos30 30 13 6 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    1967692185165622881 1472906905421303134 1108611182107569306 := by decide +kernel

theorem block1747 : Check 12 0 (many cos30 30 13 7 (many cos30 30 14 0 (many cos30 30 15 1 start)))
    191198407730693476 127592574551400894 85146446949418579 := by decide +kernel

theorem block1411 : Check 13 7 (many cos30 30 14 0 (many cos30 30 15 1 start))
    6565634462039260359877031 6975679200198859790566280 7525110601486041571232513 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 7 (many cos30 30 14 0 (many cos30 30 15 1 start))
      (fun i => ([4846310950821331159894273, 78800013215551468641611, 4322365509206827908821, 634177646719897226071, 113134767037797260088, 16686626947847734962, 1967692185165622881, 191198407730693476] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1412.1
    · exact block1634.1
    · exact block1713.1
    · exact block1738.1
    · exact block1744.1
    · exact block1745.1
    · exact block1746.1
    · exact block1747.1
  · refine merge cos30 30 (charge 832 3 2) 12 7 (many cos30 30 14 0 (many cos30 30 15 1 start))
      (fun i => ([5307713741308248305302422, 78924277457407413272117, 4072798569670916495615, 561093048269914674480, 96496173427863736962, 13527365857439864808, 1472906905421303134, 127592574551400894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1412.2.1
    · exact block1634.2.1
    · exact block1713.2.1
    · exact block1738.2.1
    · exact block1744.2.1
    · exact block1745.2.1
    · exact block1746.2.1
    · exact block1747.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 7 (many cos30 30 14 0 (many cos30 30 15 1 start))
      (fun i => ([5897978456666748865648907, 79215239195837666565183, 3859043279378057969897, 498870512104532667736, 82768220208844434045, 11038180578560651103, 1108611182107569306, 85146446949418579] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1412.2.2
    · exact block1634.2.2
    · exact block1713.2.2
    · exact block1738.2.2
    · exact block1744.2.2
    · exact block1745.2.2
    · exact block1746.2.2
    · exact block1747.2.2


theorem block1755 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    5414560977377320204913 5728899532546249026590 6072650450889816917628 := by decide +kernel

theorem block1756 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    158467678025666131673 156410479184464372086 154456915276617622905 := by decide +kernel

theorem block1757 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    14482843466127398837 14161795610454302275 13848008422746740568 := by decide +kernel

theorem block1758 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    963724482893019664 944371269255709757 925412110378328563 := by decide +kernel

theorem block1759 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    29927721456713167 29498982240621271 29076751126502761 := by decide +kernel

theorem block1760 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    602179631812222 608260366435431 614417507893038 := by decide +kernel

theorem block1761 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))))
    411260060975306 419101144664003 427091726442223 := by decide +kernel

theorem block1754 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    8346664231198662387737 8613855786669356393226 8912203599536933824856 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
      (fun i => ([5414560977377320204913, 158467678025666131673, 14482843466127398837, 963724482893019664, 29927721456713167, 602179631812222, 411260060975306] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1755.1
    · exact block1756.1
    · exact block1757.1
    · exact block1758.1
    · exact block1759.1
    · exact block1760.1
    · exact block1761.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
      (fun i => ([5728899532546249026590, 156410479184464372086, 14161795610454302275, 944371269255709757, 29498982240621271, 608260366435431, 419101144664003] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1755.2.1
    · exact block1756.2.1
    · exact block1757.2.1
    · exact block1758.2.1
    · exact block1759.2.1
    · exact block1760.2.1
    · exact block1761.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
      (fun i => ([6072650450889816917628, 154456915276617622905, 13848008422746740568, 925412110378328563, 29076751126502761, 614417507893038, 427091726442223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1755.2.2
    · exact block1756.2.2
    · exact block1757.2.2
    · exact block1758.2.2
    · exact block1759.2.2
    · exact block1760.2.2
    · exact block1761.2.2


theorem block1762 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    290849501243098412230 285642660990258031283 280564189178700819482 := by decide +kernel

theorem block1763 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    13439609646799989664 13220676310275794019 13005714993063912020 := by decide +kernel

theorem block1764 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    405584993325560821 406067685852117542 406657309965236852 := by decide +kernel

theorem block1765 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    67417181323895684 69072724987172099 70773825230316403 := by decide +kernel

theorem block1766 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    15773706523487712 16296515192941918 16837440121097143 := by decide +kernel

theorem block1767 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))))
    2149285444331595 2244108992190480 2343116025892188 := by decide +kernel

theorem block1753 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    12727474653294614272641 12919629134794805559218 13144750404843799964368 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
      (fun i => ([8346664231198662387737, 290849501243098412230, 13439609646799989664, 405584993325560821, 67417181323895684, 15773706523487712, 2149285444331595] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1754.1
    · exact block1762.1
    · exact block1763.1
    · exact block1764.1
    · exact block1765.1
    · exact block1766.1
    · exact block1767.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
      (fun i => ([8613855786669356393226, 285642660990258031283, 13220676310275794019, 406067685852117542, 69072724987172099, 16296515192941918, 2244108992190480] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1754.2.1
    · exact block1762.2.1
    · exact block1763.2.1
    · exact block1764.2.1
    · exact block1765.2.1
    · exact block1766.2.1
    · exact block1767.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
      (fun i => ([8912203599536933824856, 280564189178700819482, 13005714993063912020, 406657309965236852, 70773825230316403, 16837440121097143, 2343116025892188] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1754.2.2
    · exact block1762.2.2
    · exact block1763.2.2
    · exact block1764.2.2
    · exact block1765.2.2
    · exact block1766.2.2
    · exact block1767.2.2


theorem block1768 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    347180701425287738604 342719758394927196934 338372573631312797498 := by decide +kernel

theorem block1769 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    14422926077148291408 14574945966623346939 14734029289004486025 := by decide +kernel

theorem block1770 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    1969505287062258009 2024777038107124815 2081768453429574713 := by decide +kernel

theorem block1771 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    280017313279235577 289089501463001322 298468399477697453 := by decide +kernel

theorem block1772 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    22860076526708444 23659072020163739 24486105284133976 := by decide +kernel

theorem block1773 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    798529642310096 819823351300522 841684881469455 := by decide +kernel

theorem block1752 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    18145783876734178307681 18304703810501947697742 18498733614230169807156 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([12727474653294614272641, 347180701425287738604, 14422926077148291408, 1969505287062258009, 280017313279235577, 22860076526708444, 798529642310096] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1753.1
    · exact block1768.1
    · exact block1769.1
    · exact block1770.1
    · exact block1771.1
    · exact block1772.1
    · exact block1773.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([12919629134794805559218, 342719758394927196934, 14574945966623346939, 2024777038107124815, 289089501463001322, 23659072020163739, 819823351300522] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1753.2.1
    · exact block1768.2.1
    · exact block1769.2.1
    · exact block1770.2.1
    · exact block1771.2.1
    · exact block1772.2.1
    · exact block1773.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([13144750404843799964368, 338372573631312797498, 14734029289004486025, 2081768453429574713, 298468399477697453, 24486105284133976, 841684881469455] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1753.2.2
    · exact block1768.2.2
    · exact block1769.2.2
    · exact block1770.2.2
    · exact block1771.2.2
    · exact block1772.2.2
    · exact block1773.2.2


theorem block1775 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    266875227692320493024 264609311182805671412 262419947284745789131 := by decide +kernel

theorem block1776 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    14530581832779824259 14781358622653269263 15040327311241948609 := by decide +kernel

theorem block1777 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    2229976068260325847 2291632766284516369 2355145481105701344 := by decide +kernel

theorem block1778 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    273127951403420006 281592853776472510 290328239772341245 := by decide +kernel

theorem block1779 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    18246112991001200 18815752696090968 19403256446870216 := by decide +kernel

theorem block1780 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    359853972487260 366267927014605 372796202393808 := by decide +kernel

theorem block1774 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    524701529229205058294 528132617152188564402 531819488817406847717 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([266875227692320493024, 14530581832779824259, 2229976068260325847, 273127951403420006, 18246112991001200, 359853972487260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1775.1
    · exact block1776.1
    · exact block1777.1
    · exact block1778.1
    · exact block1779.1
    · exact block1780.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([264609311182805671412, 14781358622653269263, 2291632766284516369, 281592853776472510, 18815752696090968, 366267927014605] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1775.2.1
    · exact block1776.2.1
    · exact block1777.2.1
    · exact block1778.2.1
    · exact block1779.2.1
    · exact block1780.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([262419947284745789131, 15040327311241948609, 2355145481105701344, 290328239772341245, 19403256446870216, 372796202393808] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1775.2.2
    · exact block1776.2.2
    · exact block1777.2.2
    · exact block1778.2.2
    · exact block1779.2.2
    · exact block1780.2.2


theorem block1781 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    41370189351498224029 42399344449161022810 43458115229987118483 := by decide +kernel

theorem block1782 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    3841089997750566581 3939536494056203405 4040618121535156048 := by decide +kernel

theorem block1783 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    183137347297298263 187223961957594053 191405855710089575 := by decide +kernel

theorem block1784 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    4293621115835958 4218468009185354 4145922642127018 := by decide +kernel

theorem block1785 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    2631339062309003 2508597720289514 2391581766250823 := by decide +kernel

theorem block1751 : Check 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    27583933732520202965157 27862485969308549073550 28181439777034653994548 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([18145783876734178307681, 524701529229205058294, 41370189351498224029, 3841089997750566581, 183137347297298263, 4293621115835958, 2631339062309003] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1752.1
    · exact block1774.1
    · exact block1781.1
    · exact block1782.1
    · exact block1783.1
    · exact block1784.1
    · exact block1785.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([18304703810501947697742, 528132617152188564402, 42399344449161022810, 3939536494056203405, 187223961957594053, 4218468009185354, 2508597720289514] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1752.2.1
    · exact block1774.2.1
    · exact block1781.2.1
    · exact block1782.2.1
    · exact block1783.2.1
    · exact block1784.2.1
    · exact block1785.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([18498733614230169807156, 531819488817406847717, 43458115229987118483, 4040618121535156048, 191405855710089575, 4145922642127018, 2391581766250823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1752.2.2
    · exact block1774.2.2
    · exact block1781.2.2
    · exact block1782.2.2
    · exact block1783.2.2
    · exact block1784.2.2
    · exact block1785.2.2


theorem block1788 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    212078459799084251602 211201617194001740701 210381596245597852279 := by decide +kernel

theorem block1789 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    14686683662843165625 14978131651254045660 15277836119828683209 := by decide +kernel

theorem block1790 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    2245374733188280483 2303999232853327933 2364269803227229820 := by decide +kernel

theorem block1791 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    237630622990392476 244349698958056072 251262964896452145 := by decide +kernel

theorem block1792 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    12501837803028684 12829176004443312 13165170019115492 := by decide +kernel

theorem block1793 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    63291026968305 63761703156120 64235879620111 := by decide +kernel

theorem block1787 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    468772907931383805732 473719253392176261181 478887055914367131681 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([212078459799084251602, 14686683662843165625, 2245374733188280483, 237630622990392476, 12501837803028684, 63291026968305] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1788.1
    · exact block1789.1
    · exact block1790.1
    · exact block1791.1
    · exact block1792.1
    · exact block1793.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([211201617194001740701, 14978131651254045660, 2303999232853327933, 244349698958056072, 12829176004443312, 63761703156120] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1788.2.1
    · exact block1789.2.1
    · exact block1790.2.1
    · exact block1791.2.1
    · exact block1792.2.1
    · exact block1793.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([210381596245597852279, 15277836119828683209, 2364269803227229820, 251262964896452145, 13165170019115492, 64235879620111] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1788.2.2
    · exact block1789.2.2
    · exact block1790.2.2
    · exact block1791.2.2
    · exact block1792.2.2
    · exact block1793.2.2


theorem block1794 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    39566826281169863303 40496952511714741308 41451368494495942186 := by decide +kernel

theorem block1795 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    3208034216434695629 3281084858764484911 3355869919814186019 := by decide +kernel

theorem block1796 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    120571524541387639 122482906413857610 124440063263937824 := by decide +kernel

theorem block1797 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    8893406317317203 8556251780184400 8232984877668990 := by decide +kernel

theorem block1798 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    4841847861638338 4538077049907410 4253364397106003 := by decide +kernel

theorem block1786 : Check 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    1003274673000739078098 1020560523981023468621 1038385489163929931517 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([468772907931383805732, 39566826281169863303, 3208034216434695629, 120571524541387639, 8893406317317203, 4841847861638338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1787.1
    · exact block1794.1
    · exact block1795.1
    · exact block1796.1
    · exact block1797.1
    · exact block1798.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([473719253392176261181, 40496952511714741308, 3281084858764484911, 122482906413857610, 8556251780184400, 4538077049907410] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1787.2.1
    · exact block1794.2.1
    · exact block1795.2.1
    · exact block1796.2.1
    · exact block1797.2.1
    · exact block1798.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([478887055914367131681, 41451368494495942186, 3355869919814186019, 124440063263937824, 8232984877668990, 4253364397106003] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1787.2.2
    · exact block1794.2.2
    · exact block1795.2.2
    · exact block1796.2.2
    · exact block1797.2.2
    · exact block1798.2.2


theorem block1799 : Check 10 4 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    59060407930271272965 60190096677487821766 61349863827173805494 := by decide +kernel

theorem block1800 : Check 10 3 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    2958868875878012564 2931619112934663312 2908580644667061188 := by decide +kernel

theorem block1801 : Check 10 2 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    524569861835263508 488413623538780754 455233849920551494 := by decide +kernel

theorem block1802 : Check 10 1 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    162313598112184370 146177551385123231 131808636620455485 := by decide +kernel

theorem block1803 : Check 10 0 (many cos30 30 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    32281455680429062 27312831210166127 23108956302961543 := by decide +kernel

theorem block1750 : Check 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    43799400295327380391401 44336710496512347806322 44924472735194420642904 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([27583933732520202965157, 1003274673000739078098, 59060407930271272965, 2958868875878012564, 524569861835263508, 162313598112184370, 32281455680429062] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1751.1
    · exact block1786.1
    · exact block1799.1
    · exact block1800.1
    · exact block1801.1
    · exact block1802.1
    · exact block1803.1
  · refine merge cos30 30 (charge 832 3 2) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([27862485969308549073550, 1020560523981023468621, 60190096677487821766, 2931619112934663312, 488413623538780754, 146177551385123231, 27312831210166127] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1751.2.1
    · exact block1786.2.1
    · exact block1799.2.1
    · exact block1800.2.1
    · exact block1801.2.1
    · exact block1802.2.1
    · exact block1803.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([28181439777034653994548, 1038385489163929931517, 61349863827173805494, 2908580644667061188, 455233849920551494, 131808636620455485, 23108956302961543] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1751.2.2
    · exact block1786.2.2
    · exact block1799.2.2
    · exact block1800.2.2
    · exact block1801.2.2
    · exact block1802.2.2
    · exact block1803.2.2


theorem block1807 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    177110402944012105344 176930407730688376212 176795188374142575312 := by decide +kernel

theorem block1808 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    14150971205424720142 14432051495534419470 14720308524229295606 := by decide +kernel

theorem block1809 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    2050797040784459397 2099827988895190755 2150107634430231886 := by decide +kernel

theorem block1810 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    188586952936685738 193276932251786795 198085550237315716 := by decide +kernel

theorem block1811 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    7403997548208875 7558943890549577 7717184454041271 := by decide +kernel

theorem block1812 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    10871635666078 10838304504974 10805075533304 := by decide +kernel

theorem block1806 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    416331620560770566180 421311259158971270040 426467143531370431500 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([177110402944012105344, 14150971205424720142, 2050797040784459397, 188586952936685738, 7403997548208875, 10871635666078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1807.1
    · exact block1808.1
    · exact block1809.1
    · exact block1810.1
    · exact block1811.1
    · exact block1812.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([176930407730688376212, 14432051495534419470, 2099827988895190755, 193276932251786795, 7558943890549577, 10838304504974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1807.2.1
    · exact block1808.2.1
    · exact block1809.2.1
    · exact block1810.2.1
    · exact block1811.2.1
    · exact block1812.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([176795188374142575312, 14720308524229295606, 2150107634430231886, 198085550237315716, 7717184454041271, 10805075533304] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1807.2.2
    · exact block1808.2.2
    · exact block1809.2.2
    · exact block1810.2.2
    · exact block1811.2.2
    · exact block1812.2.2


theorem block1813 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    34751883161681085218 35492079604434934185 36249501041368862721 := by decide +kernel

theorem block1814 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    2434019979543339844 2481131622854909403 2529221067185503521 := by decide +kernel

theorem block1815 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    83644854668791589 83744814675385316 83886135334209676 := by decide +kernel

theorem block1816 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    18755447453450444 17870380489880122 17031494460655401 := by decide +kernel

theorem block1817 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    7557956882185508 6970292823056488 6428322203540229 := by decide +kernel

theorem block1805 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    869645130149324311016 883829585101076030666 898410113326581693038 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([416331620560770566180, 34751883161681085218, 2434019979543339844, 83644854668791589, 18755447453450444, 7557956882185508] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1806.1
    · exact block1813.1
    · exact block1814.1
    · exact block1815.1
    · exact block1816.1
    · exact block1817.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([421311259158971270040, 35492079604434934185, 2481131622854909403, 83744814675385316, 17870380489880122, 6970292823056488] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1806.2.1
    · exact block1813.2.1
    · exact block1814.2.1
    · exact block1815.2.1
    · exact block1816.2.1
    · exact block1817.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([426467143531370431500, 36249501041368862721, 2529221067185503521, 83886135334209676, 17031494460655401, 6428322203540229] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1806.2.2
    · exact block1813.2.2
    · exact block1814.2.2
    · exact block1815.2.2
    · exact block1816.2.2
    · exact block1817.2.2


theorem block1818 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    47910034663395475271 48550307199726767755 49215928469876737757 := by decide +kernel

theorem block1819 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    3159205353641153018 3051098329316788241 2951992574282549321 := by decide +kernel

theorem block1820 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    846640036268347767 780661317692877111 720750718809065027 := by decide +kernel

theorem block1821 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    227818905005728441 202252550699688106 179819715761440404 := by decide +kernel

theorem block1822 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    40798880066365646 33811997990298934 28021632119222525 := by decide +kernel

theorem block1804 : Check 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    1562375970392974981758 1571091683678110021104 1581591427990106598728 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([869645130149324311016, 47910034663395475271, 3159205353641153018, 846640036268347767, 227818905005728441, 40798880066365646] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1805.1
    · exact block1818.1
    · exact block1819.1
    · exact block1820.1
    · exact block1821.1
    · exact block1822.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([883829585101076030666, 48550307199726767755, 3051098329316788241, 780661317692877111, 202252550699688106, 33811997990298934] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1805.2.1
    · exact block1818.2.1
    · exact block1819.2.1
    · exact block1820.2.1
    · exact block1821.2.1
    · exact block1822.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([898410113326581693038, 49215928469876737757, 2951992574282549321, 720750718809065027, 179819715761440404, 28021632119222525] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1805.2.2
    · exact block1818.2.2
    · exact block1819.2.2
    · exact block1820.2.2
    · exact block1821.2.2
    · exact block1822.2.2


theorem block1823 : Check 11 4 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    115576220417814769205 109665863116723978553 104420266590024544262 := by decide +kernel

theorem block1824 : Check 11 3 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    23650385649818048408 21289929610083106130 19219227031332035594 := by decide +kernel

theorem block1825 : Check 11 2 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    5188766236355850393 4501447059588932723 3918960096393018648 := by decide +kernel

theorem block1826 : Check 11 1 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    843308395712486376 687630402369211177 562549209075295259 := by decide +kernel

theorem block1827 : Check 11 0 (many cos30 30 12 6 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    105061646043845590 77774253676709309 57574145872840780 := by decide +kernel

theorem block1749 : Check 12 6 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    74680489923131861666349 74393501109057945548830 74296106808102941153568 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 6 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([43799400295327380391401, 1562375970392974981758, 115576220417814769205, 23650385649818048408, 5188766236355850393, 843308395712486376, 105061646043845590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1750.1
    · exact block1804.1
    · exact block1823.1
    · exact block1824.1
    · exact block1825.1
    · exact block1826.1
    · exact block1827.1
  · refine merge cos30 30 (charge 832 3 2) 11 6 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([44336710496512347806322, 1571091683678110021104, 109665863116723978553, 21289929610083106130, 4501447059588932723, 687630402369211177, 77774253676709309] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1750.2.1
    · exact block1804.2.1
    · exact block1823.2.1
    · exact block1824.2.1
    · exact block1825.2.1
    · exact block1826.2.1
    · exact block1827.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 6 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([44924472735194420642904, 1581591427990106598728, 104420266590024544262, 19219227031332035594, 3918960096393018648, 562549209075295259, 57574145872840780] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1750.2.2
    · exact block1804.2.2
    · exact block1823.2.2
    · exact block1824.2.2
    · exact block1825.2.2
    · exact block1826.2.2
    · exact block1827.2.2


theorem block1832 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    155242379469647481312 155318640534781499056 155431135915314411296 := by decide +kernel

theorem block1833 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    13051853876827962731 13297893833393935288 13549663628251528165 := by decide +kernel

theorem block1834 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    1776026390687270920 1814487658306415442 1853830293710874932 := by decide +kernel

theorem block1835 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    143671384981500808 146778918332196304 149954696596085144 := by decide +kernel

theorem block1836 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    4073841479029455 4140385361751832 4208035229514268 := by decide +kernel

theorem block1837 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))))
    170076024308394 168022872449647 165994506168833 := by decide +kernel

theorem block1831 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    368627034415038235070 372956006228411709200 377419314316510045842 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([155242379469647481312, 13051853876827962731, 1776026390687270920, 143671384981500808, 4073841479029455, 170076024308394] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1832.1
    · exact block1833.1
    · exact block1834.1
    · exact block1835.1
    · exact block1836.1
    · exact block1837.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([155318640534781499056, 13297893833393935288, 1814487658306415442, 146778918332196304, 4140385361751832, 168022872449647] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1832.2.1
    · exact block1833.2.1
    · exact block1834.2.1
    · exact block1835.2.1
    · exact block1836.2.1
    · exact block1837.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
      (fun i => ([155431135915314411296, 13549663628251528165, 1853830293710874932, 149954696596085144, 4208035229514268, 165994506168833] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1832.2.2
    · exact block1833.2.2
    · exact block1834.2.2
    · exact block1835.2.2
    · exact block1836.2.2
    · exact block1837.2.2


theorem block1838 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    29163279145245289069 29718552178532576933 30285340578756608309 := by decide +kernel

theorem block1839 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    1793505954157439766 1821539012441337672 1850123799841016479 := by decide +kernel

theorem block1840 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    80078214524661441 78494856308594850 76997734891790609 := by decide +kernel

theorem block1841 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    31391283371407741 29686359718989705 28084971105135168 := by decide +kernel

theorem block1842 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))))
    10253233859076158 9330831548715279 8491410474699257 := by decide +kernel

theorem block1830 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    741245727348964688016 751956172403156638738 762956013712661226476 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([368627034415038235070, 29163279145245289069, 1793505954157439766, 80078214524661441, 31391283371407741, 10253233859076158] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1831.1
    · exact block1838.1
    · exact block1839.1
    · exact block1840.1
    · exact block1841.1
    · exact block1842.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([372956006228411709200, 29718552178532576933, 1821539012441337672, 78494856308594850, 29686359718989705, 9330831548715279] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1831.2.1
    · exact block1838.2.1
    · exact block1839.2.1
    · exact block1840.2.1
    · exact block1841.2.1
    · exact block1842.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
      (fun i => ([377419314316510045842, 30285340578756608309, 1850123799841016479, 76997734891790609, 28084971105135168, 8491410474699257] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1831.2.2
    · exact block1838.2.2
    · exact block1839.2.2
    · exact block1840.2.2
    · exact block1841.2.2
    · exact block1842.2.2


theorem block1843 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    39376137298024469109 39571794066884535500 39796764147932515553 := by decide +kernel

theorem block1844 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    3921816326815054404 3716465449476822580 3527694622022513473 := by decide +kernel

theorem block1845 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    1204571887903394619 1102582420055405864 1010765576204557662 := by decide +kernel

theorem block1846 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    290473010299272230 254824187145992186 223919937470093535 := by decide +kernel

theorem block1847 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))))
    48374032306501577 39428296186325328 32136881422383637 := by decide +kernel

theorem block1829 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    1413031314291832953650 1406186965105149151434 1401834661372375293070 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([741245727348964688016, 39376137298024469109, 3921816326815054404, 1204571887903394619, 290473010299272230, 48374032306501577] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1830.1
    · exact block1843.1
    · exact block1844.1
    · exact block1845.1
    · exact block1846.1
    · exact block1847.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([751956172403156638738, 39571794066884535500, 3716465449476822580, 1102582420055405864, 254824187145992186, 39428296186325328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1830.2.1
    · exact block1843.2.1
    · exact block1844.2.1
    · exact block1845.2.1
    · exact block1846.2.1
    · exact block1847.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
      (fun i => ([762956013712661226476, 39796764147932515553, 3527694622022513473, 1010765576204557662, 223919937470093535, 32136881422383637] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1830.2.2
    · exact block1843.2.2
    · exact block1844.2.2
    · exact block1845.2.2
    · exact block1846.2.2
    · exact block1847.2.2


theorem block1848 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    138902640011868353319 129367320623126907073 120893312673815201440 := by decide +kernel

theorem block1849 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    31589071083389383742 28227220766517849668 25301520570200169912 := by decide +kernel

theorem block1850 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    6482827885853857498 5567708195978401616 4800452944576735122 := by decide +kernel

theorem block1851 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    992797029703440345 797820679132822159 643419758139474078 := by decide +kernel

theorem block1852 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    118710925862471201 86243125960708927 62655368252216512 := by decide +kernel

theorem block1828 : Check 12 5 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    4667469300618274742392 4340951092036772796548 4060343398919901768334 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([1413031314291832953650, 138902640011868353319, 31589071083389383742, 6482827885853857498, 992797029703440345, 118710925862471201] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1829.1
    · exact block1848.1
    · exact block1849.1
    · exact block1850.1
    · exact block1851.1
    · exact block1852.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([1406186965105149151434, 129367320623126907073, 28227220766517849668, 5567708195978401616, 797820679132822159, 86243125960708927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1829.2.1
    · exact block1848.2.1
    · exact block1849.2.1
    · exact block1850.2.1
    · exact block1851.2.1
    · exact block1852.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([1401834661372375293070, 120893312673815201440, 25301520570200169912, 4800452944576735122, 643419758139474078, 62655368252216512] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1829.2.2
    · exact block1848.2.2
    · exact block1849.2.2
    · exact block1850.2.2
    · exact block1851.2.2
    · exact block1852.2.2


theorem block1854 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    177909313718224122389 163370324689744222756 150496342135269427779 := by decide +kernel

theorem block1855 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    41663164082681977440 36964249300328129102 32908666346122006045 := by decide +kernel

theorem block1856 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    7989438488734705879 6789303255134947984 5794191030745164030 := by decide +kernel

theorem block1857 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    1158893307211800140 917462211804217468 729094999821813695 := by decide +kernel

theorem block1858 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start))))
    133426376407032944 95104838098731219 67789671527863783 := by decide +kernel

theorem block1853 : Check 12 4 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    742180557962603014589 652908065402922665668 577241932380873271627 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([177909313718224122389, 41663164082681977440, 7989438488734705879, 1158893307211800140, 133426376407032944] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1854.1
    · exact block1855.1
    · exact block1856.1
    · exact block1857.1
    · exact block1858.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([163370324689744222756, 36964249300328129102, 6789303255134947984, 917462211804217468, 95104838098731219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1854.2.1
    · exact block1855.2.1
    · exact block1856.2.1
    · exact block1857.2.1
    · exact block1858.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 1 start)))
      (fun i => ([150496342135269427779, 32908666346122006045, 5794191030745164030, 729094999821813695, 67789671527863783] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1854.2.2
    · exact block1855.2.2
    · exact block1856.2.2
    · exact block1857.2.2
    · exact block1858.2.2


theorem block1859 : Check 12 3 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    129805521413186189981 110125654670761110992 93986470404137957557 := by decide +kernel

theorem block1860 : Check 12 2 (many cos30 30 13 4 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    18551711481918556338 14924024062226355449 12088190677259298539 := by decide +kernel

theorem block1861 : Check 12 1 (many cos30 30 13 5 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    2133674763172916715 1580783528749768241 1177830412281115590 := by decide +kernel

theorem block1862 : Check 12 0 (many cos30 30 13 6 (many cos30 30 14 1 (many cos30 30 15 1 start)))
    203543377813081428 134120255340233940 88375475958979951 := by decide +kernel

theorem block1748 : Check 13 6 (many cos30 30 14 1 (many cos30 30 15 1 start))
    200864941520786820589145 187173362793792412588398 175825544034817812439820 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 6 (many cos30 30 14 1 (many cos30 30 15 1 start))
      (fun i => ([74680489923131861666349, 4667469300618274742392, 742180557962603014589, 129805521413186189981, 18551711481918556338, 2133674763172916715, 203543377813081428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1749.1
    · exact block1828.1
    · exact block1853.1
    · exact block1859.1
    · exact block1860.1
    · exact block1861.1
    · exact block1862.1
  · refine merge cos30 30 (charge 832 3 2) 12 6 (many cos30 30 14 1 (many cos30 30 15 1 start))
      (fun i => ([74393501109057945548830, 4340951092036772796548, 652908065402922665668, 110125654670761110992, 14924024062226355449, 1580783528749768241, 134120255340233940] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1749.2.1
    · exact block1828.2.1
    · exact block1853.2.1
    · exact block1859.2.1
    · exact block1860.2.1
    · exact block1861.2.1
    · exact block1862.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 6 (many cos30 30 14 1 (many cos30 30 15 1 start))
      (fun i => ([74296106808102941153568, 4060343398919901768334, 577241932380873271627, 93986470404137957557, 12088190677259298539, 1177830412281115590, 88375475958979951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1749.2.2
    · exact block1828.2.2
    · exact block1853.2.2
    · exact block1859.2.2
    · exact block1860.2.2
    · exact block1861.2.2
    · exact block1862.2.2


theorem block1868 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))))
    142904731956402049481 143035232674473994442 143196609960862429133 := by decide +kernel

theorem block1869 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))))
    12019311916316200345 12233639436457257249 12452628717676934299 := by decide +kernel

theorem block1870 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))))
    1556643485476183278 1587757767995349418 1619527721575964820 := by decide +kernel

theorem block1871 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))))
    114368556809680602 116580879640307698 118836641276372373 := by decide +kernel

theorem block1872 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))))
    2521580503913317 2552793820733279 2584439136803082 := by decide +kernel

theorem block1873 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))))
    386276308932319 379270336287111 372391432404781 := by decide +kernel

theorem block1867 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
    334727162365584731779 338424768286505009364 342229608959561354315 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
      (fun i => ([142904731956402049481, 12019311916316200345, 1556643485476183278, 114368556809680602, 2521580503913317, 386276308932319] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1868.1
    · exact block1869.1
    · exact block1870.1
    · exact block1871.1
    · exact block1872.1
    · exact block1873.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
      (fun i => ([143035232674473994442, 12233639436457257249, 1587757767995349418, 116580879640307698, 2552793820733279, 379270336287111] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1868.2.1
    · exact block1869.2.1
    · exact block1870.2.1
    · exact block1871.2.1
    · exact block1872.2.1
    · exact block1873.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
      (fun i => ([143196609960862429133, 12452628717676934299, 1619527721575964820, 118836641276372373, 2584439136803082, 372391432404781] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1868.2.2
    · exact block1869.2.2
    · exact block1870.2.2
    · exact block1871.2.2
    · exact block1872.2.2
    · exact block1873.2.2


theorem block1874 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
    25018309703564401468 25452694858288658885 25895355683148075221 := by decide +kernel

theorem block1875 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
    1417835422791095157 1435014461824116575 1452588202774900738 := by decide +kernel

theorem block1876 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
    94647680654878535 91578024303664012 88661993569883307 := by decide +kernel

theorem block1877 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
    42097513149069364 39603093926765821 37273934447091166 := by decide +kernel

theorem block1878 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))))
    12254053418006329 11054161609116200 9971760748235653 := by decide +kernel

theorem block1866 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
    652955421526564587187 661200517972282366254 669680664487339634781 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
      (fun i => ([334727162365584731779, 25018309703564401468, 1417835422791095157, 94647680654878535, 42097513149069364, 12254053418006329] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1867.1
    · exact block1874.1
    · exact block1875.1
    · exact block1876.1
    · exact block1877.1
    · exact block1878.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
      (fun i => ([338424768286505009364, 25452694858288658885, 1435014461824116575, 91578024303664012, 39603093926765821, 11054161609116200] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1867.2.1
    · exact block1874.2.1
    · exact block1875.2.1
    · exact block1876.2.1
    · exact block1877.2.1
    · exact block1878.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
      (fun i => ([342229608959561354315, 25895355683148075221, 1452588202774900738, 88661993569883307, 37273934447091166, 9971760748235653] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1867.2.2
    · exact block1874.2.2
    · exact block1875.2.2
    · exact block1876.2.2
    · exact block1877.2.2
    · exact block1878.2.2


theorem block1879 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
    35003912608065176298 34881219234663877660 34796362324527805555 := by decide +kernel

theorem block1880 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
    4793129474351044308 4501439309185425806 4233925174998992861 := by decide +kernel

theorem block1881 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
    1489195399939725535 1356514368230307718 1237735124315652122 := by decide +kernel

theorem block1882 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
    336036952895723081 292481843478570158 255021702876168847 := by decide +kernel

theorem block1883 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))))
    53631790377013132 43244814539006284 34869505033615100 := by decide +kernel

theorem block1865 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    1342454532100158431991 1323373813688296606262 1307537665068998765491 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
      (fun i => ([652955421526564587187, 35003912608065176298, 4793129474351044308, 1489195399939725535, 336036952895723081, 53631790377013132] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1866.1
    · exact block1879.1
    · exact block1880.1
    · exact block1881.1
    · exact block1882.1
    · exact block1883.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
      (fun i => ([661200517972282366254, 34881219234663877660, 4501439309185425806, 1356514368230307718, 292481843478570158, 43244814539006284] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1866.2.1
    · exact block1879.2.1
    · exact block1880.2.1
    · exact block1881.2.1
    · exact block1882.2.1
    · exact block1883.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
      (fun i => ([669680664487339634781, 34796362324527805555, 4233925174998992861, 1237735124315652122, 255021702876168847, 34869505033615100] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1866.2.2
    · exact block1879.2.2
    · exact block1880.2.2
    · exact block1881.2.2
    · exact block1882.2.2
    · exact block1883.2.2


theorem block1884 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    161680691962326645535 149111774286701006757 137962337984623322433 := by decide +kernel

theorem block1885 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    37811623944291482088 33636086380512553475 30021073079931058076 := by decide +kernel

theorem block1886 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    7422688418338908966 6332567598033278199 5424951829916499611 := by decide +kernel

theorem block1887 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    1096683177238790922 873000348641521505 697523248633935992 := by decide +kernel

theorem block1888 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    127921414421443484 91820860582287260 65908202127090715 := by decide +kernel

theorem block1864 : Check 12 5 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))
    5157369622402786353389 4739318715048425981472 4379911036864576063981 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))
      (fun i => ([1342454532100158431991, 161680691962326645535, 37811623944291482088, 7422688418338908966, 1096683177238790922, 127921414421443484] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1865.1
    · exact block1884.1
    · exact block1885.1
    · exact block1886.1
    · exact block1887.1
    · exact block1888.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))
      (fun i => ([1323373813688296606262, 149111774286701006757, 33636086380512553475, 6332567598033278199, 873000348641521505, 91820860582287260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1865.2.1
    · exact block1884.2.1
    · exact block1885.2.1
    · exact block1886.2.1
    · exact block1887.2.1
    · exact block1888.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 1 start)))
      (fun i => ([1307537665068998765491, 137962337984623322433, 30021073079931058076, 5424951829916499611, 697523248633935992, 65908202127090715] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1865.2.2
    · exact block1884.2.2
    · exact block1885.2.2
    · exact block1886.2.2
    · exact block1887.2.2
    · exact block1888.2.2


theorem block1890 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    212649748377197568659 193926806189988200137 177402880579378341472 := by decide +kernel

theorem block1891 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    49402438234373427981 43631079929198810115 38676478788085624372 := by decide +kernel

theorem block1892 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    9073722963450655352 7657030355341282916 6490802481412632639 := by decide +kernel

theorem block1893 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    1273722947549198603 998624313604739171 786043770033007829 := by decide +kernel

theorem block1894 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start))))
    143324107865764404 100920009460580174 71061655022214375 := by decide +kernel

theorem block1889 : Check 12 4 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start)))
    868690925422427306715 760314872338490407297 668884357559378200312 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start)))
      (fun i => ([212649748377197568659, 49402438234373427981, 9073722963450655352, 1273722947549198603, 143324107865764404] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1890.1
    · exact block1891.1
    · exact block1892.1
    · exact block1893.1
    · exact block1894.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start)))
      (fun i => ([193926806189988200137, 43631079929198810115, 7657030355341282916, 998624313604739171, 100920009460580174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1890.2.1
    · exact block1891.2.1
    · exact block1892.2.1
    · exact block1893.2.1
    · exact block1894.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 1 start)))
      (fun i => ([177402880579378341472, 38676478788085624372, 6490802481412632639, 786043770033007829, 71061655022214375] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1890.2.2
    · exact block1891.2.2
    · exact block1892.2.2
    · exact block1893.2.2
    · exact block1894.2.2


theorem block1895 : Check 12 3 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 1 start)))
    148280450426236705999 125112521838805452179 106229376089267535463 := by decide +kernel

theorem block1896 : Check 12 2 (many cos30 30 13 3 (many cos30 30 14 2 (many cos30 30 15 1 start)))
    20556375020663145763 16407091207063192765 13189369677722790925 := by decide +kernel

theorem block1897 : Check 12 1 (many cos30 30 13 4 (many cos30 30 14 2 (many cos30 30 15 1 start)))
    2308521999195970102 1692579062862001510 1248272871697332710 := by decide +kernel

theorem block1898 : Check 12 0 (many cos30 30 13 5 (many cos30 30 14 2 (many cos30 30 15 1 start)))
    216365468234888535 140763519126763621 91578237870379896 := by decide +kernel

theorem block1863 : Check 13 5 (many cos30 30 14 2 (many cos30 30 15 1 start))
    21611612350248773362819 18799446366191620119474 16475871563594521533093 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 5 (many cos30 30 14 2 (many cos30 30 15 1 start))
      (fun i => ([5157369622402786353389, 868690925422427306715, 148280450426236705999, 20556375020663145763, 2308521999195970102, 216365468234888535] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1864.1
    · exact block1889.1
    · exact block1895.1
    · exact block1896.1
    · exact block1897.1
    · exact block1898.1
  · refine merge cos30 30 (charge 832 3 2) 12 5 (many cos30 30 14 2 (many cos30 30 15 1 start))
      (fun i => ([4739318715048425981472, 760314872338490407297, 125112521838805452179, 16407091207063192765, 1692579062862001510, 140763519126763621] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1864.2.1
    · exact block1889.2.1
    · exact block1895.2.1
    · exact block1896.2.1
    · exact block1897.2.1
    · exact block1898.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 5 (many cos30 30 14 2 (many cos30 30 15 1 start))
      (fun i => ([4379911036864576063981, 668884357559378200312, 106229376089267535463, 13189369677722790925, 1248272871697332710, 91578237870379896] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1864.2.2
    · exact block1889.2.2
    · exact block1895.2.2
    · exact block1896.2.2
    · exact block1897.2.2
    · exact block1898.2.2


theorem block1901 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start))))
    256368315825995276354 232517773249303137068 211547938888192703473 := by decide +kernel

theorem block1902 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start))))
    58210191817049070908 51169232855799040349 45157608530510091798 := by decide +kernel

theorem block1903 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start))))
    10255666845108993483 8592472444090023745 7233366805512764374 := by decide +kernel

theorem block1904 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start))))
    1395741142055405347 1083554759104325636 844656398093689946 := by decide +kernel

theorem block1905 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start))))
    153663923868362163 106877927445148137 74336845548444351 := by decide +kernel

theorem block1900 : Check 12 4 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start)))
    1015308193972670452922 884474773884316820284 774628004732352970721 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start)))
      (fun i => ([256368315825995276354, 58210191817049070908, 10255666845108993483, 1395741142055405347, 153663923868362163] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1901.1
    · exact block1902.1
    · exact block1903.1
    · exact block1904.1
    · exact block1905.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start)))
      (fun i => ([232517773249303137068, 51169232855799040349, 8592472444090023745, 1083554759104325636, 106877927445148137] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1901.2.1
    · exact block1902.2.1
    · exact block1903.2.1
    · exact block1904.2.1
    · exact block1905.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 0 (many cos30 30 14 3 (many cos30 30 15 1 start)))
      (fun i => ([211547938888192703473, 45157608530510091798, 7233366805512764374, 844656398093689946, 74336845548444351] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1901.2.2
    · exact block1902.2.2
    · exact block1903.2.2
    · exact block1904.2.2
    · exact block1905.2.2


theorem block1906 : Check 12 3 (many cos30 30 13 1 (many cos30 30 14 3 (many cos30 30 15 1 start)))
    168663325817384421656 141511679129136551745 119519565241349021335 := by decide +kernel

theorem block1907 : Check 12 2 (many cos30 30 13 2 (many cos30 30 14 3 (many cos30 30 15 1 start)))
    22705820044520026351 17977658111204983712 14340706105572371066 := by decide +kernel

theorem block1908 : Check 12 1 (many cos30 30 13 3 (many cos30 30 14 3 (many cos30 30 15 1 start)))
    2492433321965262779 1808238403851600327 1319811545395606875 := by decide +kernel

theorem block1909 : Check 12 0 (many cos30 30 13 4 (many cos30 30 14 3 (many cos30 30 15 1 start)))
    229670483317047337 147516966187023882 94749899938092367 := by decide +kernel

theorem block1899 : Check 13 4 (many cos30 30 14 3 (many cos30 30 15 1 start))
    2992987075616187624914 2508255901968572435908 2118711441048550944857 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 4 (many cos30 30 14 3 (many cos30 30 15 1 start))
      (fun i => ([1015308193972670452922, 168663325817384421656, 22705820044520026351, 2492433321965262779, 229670483317047337] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1900.1
    · exact block1906.1
    · exact block1907.1
    · exact block1908.1
    · exact block1909.1
  · refine merge cos30 30 (charge 832 3 2) 12 4 (many cos30 30 14 3 (many cos30 30 15 1 start))
      (fun i => ([884474773884316820284, 141511679129136551745, 17977658111204983712, 1808238403851600327, 147516966187023882] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1900.2.1
    · exact block1906.2.1
    · exact block1907.2.1
    · exact block1908.2.1
    · exact block1909.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 4 (many cos30 30 14 3 (many cos30 30 15 1 start))
      (fun i => ([774628004732352970721, 119519565241349021335, 14340706105572371066, 1319811545395606875, 94749899938092367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1900.2.2
    · exact block1906.2.2
    · exact block1907.2.2
    · exact block1908.2.2
    · exact block1909.2.2


theorem block1910 : Check 13 3 (many cos30 30 14 4 (many cos30 30 15 1 start))
    375266191247509966307 301563978455318963422 244613879035346066506 := by decide +kernel

theorem block1911 : Check 13 2 (many cos30 30 14 5 (many cos30 30 15 1 start))
    40043758113930022864 30233789612989015833 23055591508457045296 := by decide +kernel

theorem block1912 : Check 13 1 (many cos30 30 14 6 (many cos30 30 15 1 start))
    3645571002435471172 2514525293546651339 1747785693224345816 := by decide +kernel

theorem block1913 : Check 13 0 (many cos30 30 14 7 (many cos30 30 15 1 start))
    287829894911115041 175523684833515053 107037401195067445 := by decide +kernel

theorem block1410 : Check 14 7 (many cos30 30 15 1 start)
    12269883992510511615884609 12067913335541324766776660 12117154471340419425970565 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 13 7 (many cos30 30 15 1 start)
      (fun i => ([6565634462039260359877031, 200864941520786820589145, 21611612350248773362819, 2992987075616187624914, 375266191247509966307, 40043758113930022864, 3645571002435471172, 287829894911115041] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1411.1
    · exact block1748.1
    · exact block1863.1
    · exact block1899.1
    · exact block1910.1
    · exact block1911.1
    · exact block1912.1
    · exact block1913.1
  · refine merge cos30 30 (charge 832 3 2) 13 7 (many cos30 30 15 1 start)
      (fun i => ([6975679200198859790566280, 187173362793792412588398, 18799446366191620119474, 2508255901968572435908, 301563978455318963422, 30233789612989015833, 2514525293546651339, 175523684833515053] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1411.2.1
    · exact block1748.2.1
    · exact block1863.2.1
    · exact block1899.2.1
    · exact block1910.2.1
    · exact block1911.2.1
    · exact block1912.2.1
    · exact block1913.2.1
  · refine merge cos30 30 (charge 832 3 3) 13 7 (many cos30 30 15 1 start)
      (fun i => ([7525110601486041571232513, 175825544034817812439820, 16475871563594521533093, 2118711441048550944857, 244613879035346066506, 23055591508457045296, 1747785693224345816, 107037401195067445] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1411.2.2
    · exact block1748.2.2
    · exact block1863.2.2
    · exact block1899.2.2
    · exact block1910.2.2
    · exact block1911.2.2
    · exact block1912.2.2
    · exact block1913.2.2


theorem block1922 : Check 6 6 (many cos30 30 7 0 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    5289253313860818351091 5592414463484321104675 5923677169529594344435 := by decide +kernel

theorem block1923 : Check 6 5 (many cos30 30 7 1 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    155230006230478272846 153222541648178803837 151314138221238843900 := by decide +kernel

theorem block1924 : Check 6 4 (many cos30 30 7 2 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    14123799123952176744 13814727357737780835 13512555066943296713 := by decide +kernel

theorem block1925 : Check 6 3 (many cos30 30 7 3 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    930798233811080659 912399327626070162 894369294303120965 := by decide +kernel

theorem block1926 : Check 6 2 (many cos30 30 7 4 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    28361125515003743 27964597976922125 27573973835082120 := by decide +kernel

theorem block1927 : Check 6 1 (many cos30 30 7 5 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    622544913776335 629141281517603 635820848611467 := by decide +kernel

theorem block1928 : Check 6 0 (many cos30 30 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))))
    419704051422902 427788639844655 436028958404650 := by decide +kernel

theorem block1921 : Check 7 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    8155322113279798155691 8412812174260367574435 8700066956466248636479 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
      (fun i => ([5289253313860818351091, 155230006230478272846, 14123799123952176744, 930798233811080659, 28361125515003743, 622544913776335, 419704051422902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1922.1
    · exact block1923.1
    · exact block1924.1
    · exact block1925.1
    · exact block1926.1
    · exact block1927.1
    · exact block1928.1
  · refine merge cos30 30 (charge 832 3 2) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
      (fun i => ([5592414463484321104675, 153222541648178803837, 13814727357737780835, 912399327626070162, 27964597976922125, 629141281517603, 427788639844655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1922.2.1
    · exact block1923.2.1
    · exact block1924.2.1
    · exact block1925.2.1
    · exact block1926.2.1
    · exact block1927.2.1
    · exact block1928.2.1
  · refine merge cos30 30 (charge 832 3 3) 6 6 (many cos30 30 8 0 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
      (fun i => ([5923677169529594344435, 151314138221238843900, 13512555066943296713, 894369294303120965, 27573973835082120, 635820848611467, 436028958404650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1922.2.2
    · exact block1923.2.2
    · exact block1924.2.2
    · exact block1925.2.2
    · exact block1926.2.2
    · exact block1927.2.2
    · exact block1928.2.2


theorem block1929 : Check 7 5 (many cos30 30 8 1 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    283169185203912608164 278165031926827691823 273282639972057237247 := by decide +kernel

theorem block1930 : Check 7 4 (many cos30 30 8 2 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    12971180789049139214 12763860413234103923 12560258555059800252 := by decide +kernel

theorem block1931 : Check 7 3 (many cos30 30 8 3 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    395865516495091331 396622769253590337 397484849357090739 := by decide +kernel

theorem block1932 : Check 7 2 (many cos30 30 8 4 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    67893195576709918 69553042891930727 71258308387009646 := by decide +kernel

theorem block1933 : Check 7 1 (many cos30 30 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    15640596452898715 16155666953286760 16688452343340043 := by decide +kernel

theorem block1934 : Check 7 0 (many cos30 30 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))))
    2101336617631260 2192982582905350 2288625519859535 := by decide +kernel

theorem block1920 : Check 8 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    12414393512709807753699 12600018794491320940411 12817124374227732630339 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
      (fun i => ([8155322113279798155691, 283169185203912608164, 12971180789049139214, 395865516495091331, 67893195576709918, 15640596452898715, 2101336617631260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1921.1
    · exact block1929.1
    · exact block1930.1
    · exact block1931.1
    · exact block1932.1
    · exact block1933.1
    · exact block1934.1
  · refine merge cos30 30 (charge 832 3 2) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
      (fun i => ([8412812174260367574435, 278165031926827691823, 12763860413234103923, 396622769253590337, 69553042891930727, 16155666953286760, 2192982582905350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1921.2.1
    · exact block1929.2.1
    · exact block1930.2.1
    · exact block1931.2.1
    · exact block1932.2.1
    · exact block1933.2.1
    · exact block1934.2.1
  · refine merge cos30 30 (charge 832 3 3) 7 6 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
      (fun i => ([8700066956466248636479, 273282639972057237247, 12560258555059800252, 397484849357090739, 71258308387009646, 16688452343340043, 2288625519859535] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1921.2.2
    · exact block1929.2.2
    · exact block1930.2.2
    · exact block1931.2.2
    · exact block1932.2.2
    · exact block1933.2.2
    · exact block1934.2.2


theorem block1935 : Check 8 5 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    337037283883949491600 332816014994440489712 328702643469323929646 := by decide +kernel

theorem block1936 : Check 8 4 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    14167496784754779014 14321834873348127847 14483041803397183780 := by decide +kernel

theorem block1937 : Check 8 3 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    1946653243481433621 2000614184432451633 2056229991940142402 := by decide +kernel

theorem block1938 : Check 8 2 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    272599913686159882 281283050971675382 290254412420612414 := by decide +kernel

theorem block1939 : Check 8 1 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    21730404562613736 22470449801582276 23235795453497202 := by decide +kernel

theorem block1940 : Check 8 0 (many cos30 30 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    709283845663278 727095984510668 745355436929709 := by decide +kernel

theorem block1919 : Check 9 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    17689996856486340431883 17845088129072801320479 18033705437229855540731 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([12414393512709807753699, 337037283883949491600, 14167496784754779014, 1946653243481433621, 272599913686159882, 21730404562613736, 709283845663278] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1920.1
    · exact block1935.1
    · exact block1936.1
    · exact block1937.1
    · exact block1938.1
    · exact block1939.1
    · exact block1940.1
  · refine merge cos30 30 (charge 832 3 2) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([12600018794491320940411, 332816014994440489712, 14321834873348127847, 2000614184432451633, 281283050971675382, 22470449801582276, 727095984510668] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1920.2.1
    · exact block1935.2.1
    · exact block1936.2.1
    · exact block1937.2.1
    · exact block1938.2.1
    · exact block1939.2.1
    · exact block1940.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 6 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([12817124374227732630339, 328702643469323929646, 14483041803397183780, 2056229991940142402, 290254412420612414, 23235795453497202, 745355436929709] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1920.2.2
    · exact block1935.2.2
    · exact block1936.2.2
    · exact block1937.2.2
    · exact block1938.2.2
    · exact block1939.2.2
    · exact block1940.2.2


theorem block1942 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    259182657272491471245 257070889135623327077 255031998799913678038 := by decide +kernel

theorem block1943 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    14313214060792002482 14561256873462713717 14817222247353124183 := by decide +kernel

theorem block1944 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    2189730390444803947 2249349583896563804 2310733207330274565 := by decide +kernel

theorem block1945 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    263581708459219832 271582689986441183 279833782372351812 := by decide +kernel

theorem block1946 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    17071187785011391 17587116418899934 18118716251810323 := by decide +kernel

theorem block1947 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    293999291886066 298731753593772 303540393014938 := by decide +kernel

theorem block1941 : Check 9 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    512365653175082505897 515800585154655306471 519479462749165351284 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([259182657272491471245, 14313214060792002482, 2189730390444803947, 263581708459219832, 17071187785011391, 293999291886066] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1942.1
    · exact block1943.1
    · exact block1944.1
    · exact block1945.1
    · exact block1946.1
    · exact block1947.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([257070889135623327077, 14561256873462713717, 2249349583896563804, 271582689986441183, 17587116418899934, 298731753593772] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1942.2.1
    · exact block1943.2.1
    · exact block1944.2.1
    · exact block1945.2.1
    · exact block1946.2.1
    · exact block1947.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([255031998799913678038, 14817222247353124183, 2310733207330274565, 279833782372351812, 18118716251810323, 303540393014938] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1942.2.2
    · exact block1943.2.2
    · exact block1944.2.2
    · exact block1945.2.2
    · exact block1946.2.2
    · exact block1947.2.2


theorem block1948 : Check 9 4 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    40319342674818709465 41304731630103435142 42317887833689861256 := by decide +kernel

theorem block1949 : Check 9 3 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    3671272594071465000 3762972632953374874 3857063663674302053 := by decide +kernel

theorem block1950 : Check 9 2 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    168604740029173803 172198652451071704 175874007527650138 := by decide +kernel

theorem block1951 : Check 9 1 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    4631157306799403 4527383787007419 4427088929183540 := by decide +kernel

theorem block1952 : Check 9 0 (many cos30 30 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    2928240959857476 2784339069393060 2647508917341947 := by decide +kernel

theorem block1918 : Check 10 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    26886490597359225547107 27157429801983214875739 27466891649880868917387 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([17689996856486340431883, 512365653175082505897, 40319342674818709465, 3671272594071465000, 168604740029173803, 4631157306799403, 2928240959857476] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1919.1
    · exact block1941.1
    · exact block1948.1
    · exact block1949.1
    · exact block1950.1
    · exact block1951.1
    · exact block1952.1
  · refine merge cos30 30 (charge 832 3 2) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([17845088129072801320479, 515800585154655306471, 41304731630103435142, 3762972632953374874, 172198652451071704, 4527383787007419, 2784339069393060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1919.2.1
    · exact block1941.2.1
    · exact block1948.2.1
    · exact block1949.2.1
    · exact block1950.2.1
    · exact block1951.2.1
    · exact block1952.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 6 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([18033705437229855540731, 519479462749165351284, 42317887833689861256, 3857063663674302053, 175874007527650138, 4427088929183540, 2647508917341947] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1919.2.2
    · exact block1941.2.2
    · exact block1948.2.2
    · exact block1949.2.2
    · exact block1950.2.2
    · exact block1951.2.2
    · exact block1952.2.2


theorem block1955 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    206194021575746066550 205404805537442661952 204669808306128213054 := by decide +kernel

theorem block1956 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    14436146733500838564 14720427264399707773 15012605591977191956 := by decide +kernel

theorem block1957 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    2187033463349167108 2243064515776080662 2300637000248616539 := by decide +kernel

theorem block1958 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    226749919256152177 232998356793210527 239422643121654361 := by decide +kernel

theorem block1959 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    11419080724740143 11706058912448711 12000329915966135 := by decide +kernel

theorem block1960 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    35420957230325 35617833864302 35815804777260 := by decide +kernel

theorem block1954 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    457091480913823892510 461909151839619362866 466936328184607306174 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([206194021575746066550, 14436146733500838564, 2187033463349167108, 226749919256152177, 11419080724740143, 35420957230325] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1955.1
    · exact block1956.1
    · exact block1957.1
    · exact block1958.1
    · exact block1959.1
    · exact block1960.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([205404805537442661952, 14720427264399707773, 2243064515776080662, 232998356793210527, 11706058912448711, 35617833864302] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1955.2.1
    · exact block1956.2.1
    · exact block1957.2.1
    · exact block1958.2.1
    · exact block1959.2.1
    · exact block1960.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([204669808306128213054, 15012605591977191956, 2300637000248616539, 239422643121654361, 12000329915966135, 35815804777260] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1955.2.2
    · exact block1956.2.2
    · exact block1957.2.2
    · exact block1958.2.2
    · exact block1959.2.2
    · exact block1960.2.2


theorem block1961 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    38267896985951888600 39147946067155062961 40050438828474575771 := by decide +kernel

theorem block1962 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    3028998076741701580 3095849441999360247 3164241696279842183 := by decide +kernel

theorem block1963 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    110368814074621857 111907447076161679 113486489489366964 := by decide +kernel

theorem block1964 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    10217192477982206 9810919835435397 9422169458747080 := by decide +kernel

theorem block1965 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    5266784384471724 4922637772478974 4600978675049243 := by decide +kernel

theorem block1953 : Check 10 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    970745791467522261918 987117583952791495604 1003990308353997450500 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([457091480913823892510, 38267896985951888600, 3028998076741701580, 110368814074621857, 10217192477982206, 5266784384471724] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1954.1
    · exact block1961.1
    · exact block1962.1
    · exact block1963.1
    · exact block1964.1
    · exact block1965.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([461909151839619362866, 39147946067155062961, 3095849441999360247, 111907447076161679, 9810919835435397, 4922637772478974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1954.2.1
    · exact block1961.2.1
    · exact block1962.2.1
    · exact block1963.2.1
    · exact block1964.2.1
    · exact block1965.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([466936328184607306174, 40050438828474575771, 3164241696279842183, 113486489489366964, 9422169458747080, 4600978675049243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1954.2.2
    · exact block1961.2.2
    · exact block1962.2.2
    · exact block1963.2.2
    · exact block1964.2.2
    · exact block1965.2.2


theorem block1966 : Check 10 4 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    56169669957602080967 57189506524933397063 58237287474873520854 := by decide +kernel

theorem block1967 : Check 10 3 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    2911865326194322228 2871863935767883567 2836625456012033593 := by decide +kernel

theorem block1968 : Check 10 2 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    572196051813756538 531809979064399900 494813115163200848 := by decide +kernel

theorem block1969 : Check 10 1 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    172719788292925950 155177889329596604 139595709866052502 := by decide +kernel

theorem block1970 : Check 10 0 (many cos30 30 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    33654701110873098 28374954973160164 23923494880444628 := by decide +kernel

theorem block1917 : Check 11 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    42544161897275348334415 43052953977480598791951 43609961299188973689603 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([26886490597359225547107, 970745791467522261918, 56169669957602080967, 2911865326194322228, 572196051813756538, 172719788292925950, 33654701110873098] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1918.1
    · exact block1953.1
    · exact block1966.1
    · exact block1967.1
    · exact block1968.1
    · exact block1969.1
    · exact block1970.1
  · refine merge cos30 30 (charge 832 3 2) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([27157429801983214875739, 987117583952791495604, 57189506524933397063, 2871863935767883567, 531809979064399900, 155177889329596604, 28374954973160164] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1918.2.1
    · exact block1953.2.1
    · exact block1966.2.1
    · exact block1967.2.1
    · exact block1968.2.1
    · exact block1969.2.1
    · exact block1970.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 6 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([27466891649880868917387, 1003990308353997450500, 58237287474873520854, 2836625456012033593, 494813115163200848, 139595709866052502, 23923494880444628] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1918.2.2
    · exact block1953.2.2
    · exact block1966.2.2
    · exact block1967.2.2
    · exact block1968.2.2
    · exact block1969.2.2
    · exact block1970.2.2


theorem block1974 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    172299916101733338883 172162158600014369729 172067013801480186455 := by decide +kernel

theorem block1975 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    13834183058976101326 14104989283196822760 14382566957996806298 := by decide +kernel

theorem block1976 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    1978758931163809365 2024986657966175101 2072363157641682360 := by decide +kernel

theorem block1977 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    177422531243925658 181697077240096796 186076329090784957 := by decide +kernel

theorem block1978 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    6532563030996776 6662379341773364 6794816801985709 := by decide +kernel

theorem block1979 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    29736432384420 29585801021209 29435932688590 := by decide +kernel

theorem block1973 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    404509463045876822903 409281221022811892857 414217843308383231995 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([172299916101733338883, 13834183058976101326, 1978758931163809365, 177422531243925658, 6532563030996776, 29736432384420] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1974.1
    · exact block1975.1
    · exact block1976.1
    · exact block1977.1
    · exact block1978.1
    · exact block1979.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([172162158600014369729, 14104989283196822760, 2024986657966175101, 181697077240096796, 6662379341773364, 29585801021209] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1974.2.1
    · exact block1975.2.1
    · exact block1976.2.1
    · exact block1977.2.1
    · exact block1978.2.1
    · exact block1979.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([172067013801480186455, 14382566957996806298, 2072363157641682360, 186076329090784957, 6794816801985709, 29435932688590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1974.2.2
    · exact block1975.2.2
    · exact block1976.2.2
    · exact block1977.2.2
    · exact block1978.2.2
    · exact block1979.2.2


theorem block1980 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    33289911706802916115 33980426691909215049 34686580931686565113 := by decide +kernel

theorem block1981 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    2266604356729915082 2308641328637606140 2351528676735940205 := by decide +kernel

theorem block1982 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    79919392720192223 79668430259370856 79463923880379350 := by decide +kernel

theorem block1983 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    21190982177710240 20158801662628137 19182435258858025 := by decide +kernel

theorem block1984 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    8111946792317571 7459450923737875 6859439479601986 := by decide +kernel

theorem block1972 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    836421166672288946645 849656022070727820387 863256010489172744877 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([404509463045876822903, 33289911706802916115, 2266604356729915082, 79919392720192223, 21190982177710240, 8111946792317571] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1973.1
    · exact block1980.1
    · exact block1981.1
    · exact block1982.1
    · exact block1983.1
    · exact block1984.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([409281221022811892857, 33980426691909215049, 2308641328637606140, 79668430259370856, 20158801662628137, 7459450923737875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1973.2.1
    · exact block1980.2.1
    · exact block1981.2.1
    · exact block1982.2.1
    · exact block1983.2.1
    · exact block1984.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([414217843308383231995, 34686580931686565113, 2351528676735940205, 79463923880379350, 19182435258858025, 6859439479601986] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1973.2.2
    · exact block1980.2.2
    · exact block1981.2.2
    · exact block1982.2.2
    · exact block1983.2.2
    · exact block1984.2.2


theorem block1985 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    45446391896107632562 45980151170406723961 46539095887918773832 := by decide +kernel

theorem block1986 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    3262787729664002350 3135908860779315098 3019351600368492584 := by decide +kernel

theorem block1987 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    918095624327120184 845211877669274071 779153615331346590 := by decide +kernel

theorem block1988 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    240811637964133750 213240008968854008 189110582184665658 := by decide +kernel

theorem block1989 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    42389188629123748 35003198370982149 28904160136637526 := by decide +kernel

theorem block1971 : Check 11 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    1515465629839357640921 1520690141484889339005 1527807102308753567229 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([836421166672288946645, 45446391896107632562, 3262787729664002350, 918095624327120184, 240811637964133750, 42389188629123748] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1972.1
    · exact block1985.1
    · exact block1986.1
    · exact block1987.1
    · exact block1988.1
    · exact block1989.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([849656022070727820387, 45980151170406723961, 3135908860779315098, 845211877669274071, 213240008968854008, 35003198370982149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1972.2.1
    · exact block1985.2.1
    · exact block1986.2.1
    · exact block1987.2.1
    · exact block1988.2.1
    · exact block1989.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([863256010489172744877, 46539095887918773832, 3019351600368492584, 779153615331346590, 189110582184665658, 28904160136637526] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1972.2.2
    · exact block1985.2.2
    · exact block1986.2.2
    · exact block1987.2.2
    · exact block1988.2.2
    · exact block1989.2.2


theorem block1990 : Check 11 4 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    119252317825250942204 112627182409893911439 106739983677059669764 := by decide +kernel

theorem block1991 : Check 11 3 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    25242452407720732710 22685469109975842892 20446155903195583213 := by decide +kernel

theorem block1992 : Check 11 2 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    5457489839940931761 4724439488733893631 4104624418755940591 := by decide +kernel

theorem block1993 : Check 11 1 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    874713221203854654 710999880671487305 579873229048801939 := by decide +kernel

theorem block1994 : Check 11 0 (many cos30 30 12 6 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    107944338209391647 79583930365581570 58674702883885800 := by decide +kernel

theorem block1916 : Check 12 6 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    73408331847800378572923 72964012503417497663551 72719631193492254401599 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 6 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([42544161897275348334415, 1515465629839357640921, 119252317825250942204, 25242452407720732710, 5457489839940931761, 874713221203854654, 107944338209391647] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1917.1
    · exact block1971.1
    · exact block1990.1
    · exact block1991.1
    · exact block1992.1
    · exact block1993.1
    · exact block1994.1
  · refine merge cos30 30 (charge 832 3 2) 11 6 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([43052953977480598791951, 1520690141484889339005, 112627182409893911439, 22685469109975842892, 4724439488733893631, 710999880671487305, 79583930365581570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1917.2.1
    · exact block1971.2.1
    · exact block1990.2.1
    · exact block1991.2.1
    · exact block1992.2.1
    · exact block1993.2.1
    · exact block1994.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 6 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([43609961299188973689603, 1527807102308753567229, 106739983677059669764, 20446155903195583213, 4104624418755940591, 579873229048801939, 58674702883885800] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1917.2.2
    · exact block1971.2.2
    · exact block1990.2.2
    · exact block1991.2.2
    · exact block1992.2.2
    · exact block1993.2.2
    · exact block1994.2.2


theorem block1999 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    150974799853326970370 151066290284499392224 151192064064215147896 := by decide +kernel

theorem block2000 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    12675501470479687247 12909790289949066025 13149408933240830706 := by decide +kernel

theorem block2001 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    1696813192410403615 1732560852658925512 1769104422452162719 := by decide +kernel

theorem block2002 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    133040576097841322 135810769725039407 138639521138293339 := by decide +kernel

theorem block2003 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    3462728724301563 3515095680105109 3568275515607885 := by decide +kernel

theorem block2004 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))))
    234438892726603 231119621106162 227847344947788 := by decide +kernel

theorem block1998 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    356530108684878669536 360620092350634031418 364834245142060390852 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([150974799853326970370, 12675501470479687247, 1696813192410403615, 133040576097841322, 3462728724301563, 234438892726603] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1999.1
    · exact block2000.1
    · exact block2001.1
    · exact block2002.1
    · exact block2003.1
    · exact block2004.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([151066290284499392224, 12909790289949066025, 1732560852658925512, 135810769725039407, 3515095680105109, 231119621106162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1999.2.1
    · exact block2000.2.1
    · exact block2001.2.1
    · exact block2002.2.1
    · exact block2003.2.1
    · exact block2004.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
      (fun i => ([151192064064215147896, 13149408933240830706, 1769104422452162719, 138639521138293339, 3568275515607885, 227847344947788] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1999.2.2
    · exact block2000.2.2
    · exact block2001.2.2
    · exact block2002.2.2
    · exact block2003.2.2
    · exact block2004.2.2


theorem block2005 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    27653259563884601720 28163405490257276792 28683819094371803558 := by decide +kernel

theorem block2006 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    1651613718825495517 1675600849425419557 1700070505380450179 := by decide +kernel

theorem block2007 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    83343371001039349 81293507085847350 79348891795979495 := by decide +kernel

theorem block2008 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    34858684752918687 32907414316183726 31078334825214374 := by decide +kernel

theorem block2009 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))))
    10918408359780172 9906327871618199 8988062056874321 := by decide +kernel

theorem block1997 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    708932806604574115800 718731257434277850066 728797052416511921384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([356530108684878669536, 27653259563884601720, 1651613718825495517, 83343371001039349, 34858684752918687, 10918408359780172] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1998.1
    · exact block2005.1
    · exact block2006.1
    · exact block2007.1
    · exact block2008.1
    · exact block2009.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([360620092350634031418, 28163405490257276792, 1675600849425419557, 81293507085847350, 32907414316183726, 9906327871618199] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1998.2.1
    · exact block2005.2.1
    · exact block2006.2.1
    · exact block2007.2.1
    · exact block2008.2.1
    · exact block2009.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
      (fun i => ([364834245142060390852, 28683819094371803558, 1700070505380450179, 79348891795979495, 31078334825214374, 8988062056874321] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1998.2.2
    · exact block2005.2.2
    · exact block2006.2.2
    · exact block2007.2.2
    · exact block2008.2.2
    · exact block2009.2.2


theorem block2010 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    37584861163156053719 37670819826153630482 37788336400284484181 := by decide +kernel

theorem block2011 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    4183173578177923946 3950425106424790768 3736591525136558967 := by decide +kernel

theorem block2012 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    1297932884910544400 1186094411212572978 1085602981338156497 := by decide +kernel

theorem block2013 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    305682824857513586 267448204709323288 234391768981608768 := by decide +kernel

theorem block2014 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))))
    50142057894165332 40718831955012645 33066518316422970 := by decide +kernel

theorem block1996 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    1382002163997309540334 1371042871849117891526 1362801786036525878114 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([708932806604574115800, 37584861163156053719, 4183173578177923946, 1297932884910544400, 305682824857513586, 50142057894165332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1997.1
    · exact block2010.1
    · exact block2011.1
    · exact block2012.1
    · exact block2013.1
    · exact block2014.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([718731257434277850066, 37670819826153630482, 3950425106424790768, 1186094411212572978, 267448204709323288, 40718831955012645] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1997.2.1
    · exact block2010.2.1
    · exact block2011.2.1
    · exact block2012.2.1
    · exact block2013.2.1
    · exact block2014.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
      (fun i => ([728797052416511921384, 37788336400284484181, 3736591525136558967, 1085602981338156497, 234391768981608768, 33066518316422970] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1997.2.2
    · exact block2010.2.2
    · exact block2011.2.2
    · exact block2012.2.2
    · exact block2013.2.2
    · exact block2014.2.2


theorem block2015 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    145894109744876713767 135380354216065293448 126040767495056818054 := by decide +kernel

theorem block2016 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    33633958104066237142 30008220728810473116 26858422232810990927 := by decide +kernel

theorem block2017 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    6796700200330843322 5824100799442987476 5010589400176785381 := by decide +kernel

theorem block2018 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    1027734366477585150 823232501129340944 661806684942488969 := by decide +kernel

theorem block2019 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    121820566657198236 88138197950109082 63768722729328977 := by decide +kernel

theorem block1995 : Check 12 5 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    4816154609086430784996 4459782329542379514870 4153378636236414170998 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([1382002163997309540334, 145894109744876713767, 33633958104066237142, 6796700200330843322, 1027734366477585150, 121820566657198236] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1996.1
    · exact block2015.1
    · exact block2016.1
    · exact block2017.1
    · exact block2018.1
    · exact block2019.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([1371042871849117891526, 135380354216065293448, 30008220728810473116, 5824100799442987476, 823232501129340944, 88138197950109082] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1996.2.1
    · exact block2015.2.1
    · exact block2016.2.1
    · exact block2017.2.1
    · exact block2018.2.1
    · exact block2019.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([1362801786036525878114, 126040767495056818054, 26858422232810990927, 5010589400176785381, 661806684942488969, 63768722729328977] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1996.2.2
    · exact block2015.2.2
    · exact block2016.2.2
    · exact block2017.2.2
    · exact block2018.2.2
    · exact block2019.2.2


theorem block2021 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    188907106223778728072 173019660765386680438 158966380703334429711 := by decide +kernel

theorem block2022 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    44219105884799758571 39171293209503102154 34822492736293584933 := by decide +kernel

theorem block2023 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    8352155766628177317 7080721023411485464 6029074744267287286 := by decide +kernel

theorem block2024 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    1197541467361080754 944921306882451628 748470118231390525 := by decide +kernel

theorem block2025 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start))))
    136769459165110717 97081610665059146 68910407241899516 := by decide +kernel

theorem block2020 : Check 12 4 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    783621330003449407848 688118098594166547238 607297726755372893095 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([188907106223778728072, 44219105884799758571, 8352155766628177317, 1197541467361080754, 136769459165110717] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2021.1
    · exact block2022.1
    · exact block2023.1
    · exact block2024.1
    · exact block2025.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([173019660765386680438, 39171293209503102154, 7080721023411485464, 944921306882451628, 97081610665059146] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2021.2.1
    · exact block2022.2.1
    · exact block2023.2.1
    · exact block2024.2.1
    · exact block2025.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 2 start)))
      (fun i => ([158966380703334429711, 34822492736293584933, 6029074744267287286, 748470118231390525, 68910407241899516] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2021.2.2
    · exact block2022.2.2
    · exact block2023.2.2
    · exact block2024.2.2
    · exact block2025.2.2


theorem block2026 : Check 12 3 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    135964587572301583082 115137393126072203169 98092973907084252341 := by decide +kernel

theorem block2027 : Check 12 2 (many cos30 30 13 4 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    19225102775053521818 15424409194570057839 12461417991621436170 := by decide +kernel

theorem block2028 : Check 12 1 (many cos30 30 13 5 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    2192656304626043308 1618708423369627792 1201876723931497699 := by decide +kernel

theorem block2029 : Check 12 0 (many cos30 30 13 6 (many cos30 30 14 0 (many cos30 30 15 2 start)))
    207880038083298527 136382368845139868 89475404677185061 := by decide +kernel

theorem block1915 : Check 13 6 (many cos30 30 14 0 (many cos30 30 15 2 start))
    205022119967551142414059 190211847969337468552287 177920141333668410496747 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 6 (many cos30 30 14 0 (many cos30 30 15 2 start))
      (fun i => ([73408331847800378572923, 4816154609086430784996, 783621330003449407848, 135964587572301583082, 19225102775053521818, 2192656304626043308, 207880038083298527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1916.1
    · exact block1995.1
    · exact block2020.1
    · exact block2026.1
    · exact block2027.1
    · exact block2028.1
    · exact block2029.1
  · refine merge cos30 30 (charge 832 3 2) 12 6 (many cos30 30 14 0 (many cos30 30 15 2 start))
      (fun i => ([72964012503417497663551, 4459782329542379514870, 688118098594166547238, 115137393126072203169, 15424409194570057839, 1618708423369627792, 136382368845139868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1916.2.1
    · exact block1995.2.1
    · exact block2020.2.1
    · exact block2026.2.1
    · exact block2027.2.1
    · exact block2028.2.1
    · exact block2029.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 6 (many cos30 30 14 0 (many cos30 30 15 2 start))
      (fun i => ([72719631193492254401599, 4153378636236414170998, 607297726755372893095, 98092973907084252341, 12461417991621436170, 1201876723931497699, 89475404677185061] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1916.2.2
    · exact block1995.2.2
    · exact block2020.2.2
    · exact block2026.2.2
    · exact block2027.2.2
    · exact block2028.2.2
    · exact block2029.2.2


theorem block2035 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))))
    138883370885810474646 139015891347182002127 139177471142292302161 := by decide +kernel

theorem block2036 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))))
    11608551056603453514 11810781432770949257 12017299118975587453 := by decide +kernel

theorem block2037 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))))
    1475247094395244545 1503830425114516737 1532996956928433384 := by decide +kernel

theorem block2038 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))))
    104482314556866613 106417658971919375 108389395854124856 := by decide +kernel

theorem block2039 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))))
    2122839198834121 2144858623495703 2167178623400220 := by decide +kernel

theorem block2040 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))))
    483762246923214 473953886980833 464344393166124 := by decide +kernel

theorem block2034 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
    322522657920012393154 325977090611488757073 329529725587968834099 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
      (fun i => ([138883370885810474646, 11608551056603453514, 1475247094395244545, 104482314556866613, 2122839198834121, 483762246923214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2035.1
    · exact block2036.1
    · exact block2037.1
    · exact block2038.1
    · exact block2039.1
    · exact block2040.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
      (fun i => ([139015891347182002127, 11810781432770949257, 1503830425114516737, 106417658971919375, 2144858623495703, 473953886980833] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2035.2.1
    · exact block2036.2.1
    · exact block2037.2.1
    · exact block2038.2.1
    · exact block2039.2.1
    · exact block2040.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
      (fun i => ([139177471142292302161, 12017299118975587453, 1532996956928433384, 108389395854124856, 2167178623400220, 464344393166124] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2035.2.2
    · exact block2036.2.2
    · exact block2037.2.2
    · exact block2038.2.2
    · exact block2039.2.2
    · exact block2040.2.2


theorem block2041 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
    23530506298372745753 23924368770625100743 24325510722518713284 := by decide +kernel

theorem block2042 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
    1300936760115484197 1314627064096504595 1328682789495353158 := by decide +kernel

theorem block2043 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
    103302282449589610 99597280744157519 96079206728346943 := by decide +kernel

theorem block2044 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
    46296853905040780 43471379782103056 40838537237242651 := by decide +kernel

theorem block2045 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))))
    12994546060191894 11686272530820488 10509714231802318 := by decide +kernel

theorem block2033 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
    622248947690655790372 629625314444687049919 637221874765634934955 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
      (fun i => ([322522657920012393154, 23530506298372745753, 1300936760115484197, 103302282449589610, 46296853905040780, 12994546060191894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2034.1
    · exact block2041.1
    · exact block2042.1
    · exact block2043.1
    · exact block2044.1
    · exact block2045.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
      (fun i => ([325977090611488757073, 23924368770625100743, 1314627064096504595, 99597280744157519, 43471379782103056, 11686272530820488] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2034.2.1
    · exact block2041.2.1
    · exact block2042.2.1
    · exact block2043.2.1
    · exact block2044.2.1
    · exact block2045.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
      (fun i => ([329529725587968834099, 24325510722518713284, 1328682789495353158, 96079206728346943, 40838537237242651, 10509714231802318] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2034.2.2
    · exact block2041.2.2
    · exact block2042.2.2
    · exact block2043.2.2
    · exact block2044.2.2
    · exact block2045.2.2


theorem block2046 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
    33824133605317760441 33583219523407273373 33384524105172831352 := by decide +kernel

theorem block2047 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
    5174657368148451393 4847589794839012173 4547962956369386554 := by decide +kernel

theorem block2048 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
    1598024636128017521 1453155248099932203 1323717583466432146 := by decide +kernel

theorem block2049 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
    352744774324561505 306178513662095133 266239145779549769 := by decide +kernel

theorem block2050 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))))
    55516361397842527 44597528871650655 35826187656725784 := by decide +kernel

theorem block2032 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    1325314654870708733446 1301534923337175278409 1281328610416832488923 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
      (fun i => ([622248947690655790372, 33824133605317760441, 5174657368148451393, 1598024636128017521, 352744774324561505, 55516361397842527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2033.1
    · exact block2046.1
    · exact block2047.1
    · exact block2048.1
    · exact block2049.1
    · exact block2050.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
      (fun i => ([629625314444687049919, 33583219523407273373, 4847589794839012173, 1453155248099932203, 306178513662095133, 44597528871650655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2033.2.1
    · exact block2046.2.1
    · exact block2047.2.1
    · exact block2048.2.1
    · exact block2049.2.1
    · exact block2050.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
      (fun i => ([637221874765634934955, 33384524105172831352, 4547962956369386554, 1323717583466432146, 266239145779549769, 35826187656725784] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2033.2.2
    · exact block2046.2.2
    · exact block2047.2.2
    · exact block2048.2.2
    · exact block2049.2.2
    · exact block2050.2.2


theorem block2051 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    171210625024092900198 157440323437436848441 145236182496165200364 := by decide +kernel

theorem block2052 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    40178610500501689723 35686961463804958346 31805254139257709688 := by decide +kernel

theorem block2053 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    7767262059857623942 6611102643571753029 5650836990541744041 := by decide +kernel

theorem block2054 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    1133949229596670488 899706011974373384 716541357776063396 := by decide +kernel

theorem block2055 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    131177371536972844 93767585341549052 67026499751952450 := by decide +kernel

theorem block2031 : Check 12 5 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))
    5360859904177232009754 4907281871438361779363 4517435716806279953443 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))
      (fun i => ([1325314654870708733446, 171210625024092900198, 40178610500501689723, 7767262059857623942, 1133949229596670488, 131177371536972844] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2032.1
    · exact block2051.1
    · exact block2052.1
    · exact block2053.1
    · exact block2054.1
    · exact block2055.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))
      (fun i => ([1301534923337175278409, 157440323437436848441, 35686961463804958346, 6611102643571753029, 899706011974373384, 93767585341549052] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2032.2.1
    · exact block2051.2.1
    · exact block2052.2.1
    · exact block2053.2.1
    · exact block2054.2.1
    · exact block2055.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 2 start)))
      (fun i => ([1281328610416832488923, 145236182496165200364, 31805254139257709688, 5650836990541744041, 716541357776063396, 67026499751952450] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2032.2.2
    · exact block2051.2.2
    · exact block2052.2.2
    · exact block2053.2.2
    · exact block2054.2.2
    · exact block2055.2.2


theorem block2057 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    226661448895900305760 206284869410553909985 188323871391079266643 := by decide +kernel

theorem block2058 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    52318791783285085241 46133583770213279690 40833531155678462058 := by decide +kernel

theorem block2059 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    9469489234931580665 7971522885899763212 6741475443710244322 := by decide +kernel

theorem block2060 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    1314809561316431010 1027373826065558276 805997991753829170 := by decide +kernel

theorem block2061 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start))))
    146817387611240477 102945932763163538 72183991589197883 := by decide +kernel

theorem block2056 : Check 12 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start)))
    916902508964444563600 801193186192162946033 703734410887102526403 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start)))
      (fun i => ([226661448895900305760, 52318791783285085241, 9469489234931580665, 1314809561316431010, 146817387611240477] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2057.1
    · exact block2058.1
    · exact block2059.1
    · exact block2060.1
    · exact block2061.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start)))
      (fun i => ([206284869410553909985, 46133583770213279690, 7971522885899763212, 1027373826065558276, 102945932763163538] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2057.2.1
    · exact block2058.2.1
    · exact block2059.2.1
    · exact block2060.2.1
    · exact block2061.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 2 start)))
      (fun i => ([188323871391079266643, 40833531155678462058, 6741475443710244322, 805997991753829170, 72183991589197883] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2057.2.2
    · exact block2058.2.2
    · exact block2059.2.2
    · exact block2060.2.2
    · exact block2061.2.2


theorem block2062 : Check 12 3 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 2 start)))
    155084266037830130202 130604325620335454654 110694170638054044620 := by decide +kernel

theorem block2063 : Check 12 2 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 2 start)))
    21278818973979760370 16937351470105581997 13579899158517676218 := by decide +kernel

theorem block2064 : Check 12 1 (many cos30 30 13 4 (many cos30 30 14 1 (many cos30 30 15 2 start)))
    2370580359372249433 1731829518075011060 1272705536307321500 := by decide +kernel

theorem block2065 : Check 12 0 (many cos30 30 13 5 (many cos30 30 14 1 (many cos30 30 15 2 start)))
    220866247528423328 143063664954010861 92667904032912703 := by decide +kernel

theorem block2030 : Check 13 5 (many cos30 30 14 1 (many cos30 30 15 2 start))
    22632275301923953184570 19641499274506385217965 17173720399714520026209 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 5 (many cos30 30 14 1 (many cos30 30 15 2 start))
      (fun i => ([5360859904177232009754, 916902508964444563600, 155084266037830130202, 21278818973979760370, 2370580359372249433, 220866247528423328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2031.1
    · exact block2056.1
    · exact block2062.1
    · exact block2063.1
    · exact block2064.1
    · exact block2065.1
  · refine merge cos30 30 (charge 832 3 2) 12 5 (many cos30 30 14 1 (many cos30 30 15 2 start))
      (fun i => ([4907281871438361779363, 801193186192162946033, 130604325620335454654, 16937351470105581997, 1731829518075011060, 143063664954010861] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2031.2.1
    · exact block2056.2.1
    · exact block2062.2.1
    · exact block2063.2.1
    · exact block2064.2.1
    · exact block2065.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 5 (many cos30 30 14 1 (many cos30 30 15 2 start))
      (fun i => ([4517435716806279953443, 703734410887102526403, 110694170638054044620, 13579899158517676218, 1272705536307321500, 92667904032912703] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2031.2.2
    · exact block2056.2.2
    · exact block2062.2.2
    · exact block2063.2.2
    · exact block2064.2.2
    · exact block2065.2.2


theorem block2068 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start))))
    273718478250079394250 247846476582676969702 225130116899898365456 := by decide +kernel

theorem block2069 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start))))
    61512034197856873573 53983181505146544111 47567128468030807320 := by decide +kernel

theorem block2070 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start))))
    10685967426623228407 8930564246758982707 7499769492740615997 := by decide +kernel

theorem block2071 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start))))
    1439333518477839502 1113588508906616984 865154146265418616 := by decide +kernel

theorem block2072 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start))))
    157309712695166747 108951330614311723 75458738302010580 := by decide +kernel

theorem block2067 : Check 12 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start)))
    1070853598066305396618 931423524120905638614 814553884963245172936 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start)))
      (fun i => ([273718478250079394250, 61512034197856873573, 10685967426623228407, 1439333518477839502, 157309712695166747] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2068.1
    · exact block2069.1
    · exact block2070.1
    · exact block2071.1
    · exact block2072.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start)))
      (fun i => ([247846476582676969702, 53983181505146544111, 8930564246758982707, 1113588508906616984, 108951330614311723] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2068.2.1
    · exact block2069.2.1
    · exact block2070.2.1
    · exact block2071.2.1
    · exact block2072.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 0 (many cos30 30 14 2 (many cos30 30 15 2 start)))
      (fun i => ([225130116899898365456, 47567128468030807320, 7499769492740615997, 865154146265418616, 75458738302010580] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2068.2.2
    · exact block2069.2.2
    · exact block2070.2.2
    · exact block2071.2.2
    · exact block2072.2.2


theorem block2073 : Check 12 3 (many cos30 30 13 1 (many cos30 30 14 2 (many cos30 30 15 2 start)))
    176147755052668777208 147501904513145856904 124349597727279727330 := by decide +kernel

theorem block2074 : Check 12 2 (many cos30 30 13 2 (many cos30 30 14 2 (many cos30 30 15 2 start)))
    23479086143323150142 18538121476749369242 14748146211027313119 := by decide +kernel

theorem block2075 : Check 12 1 (many cos30 30 13 3 (many cos30 30 14 2 (many cos30 30 15 2 start)))
    2557635318342209330 1848793782050113656 1344586625200210310 := by decide +kernel

theorem block2076 : Check 12 0 (many cos30 30 13 4 (many cos30 30 14 2 (many cos30 30 15 2 start)))
    234337299724727042 149853284415095947 95827710212460480 := by decide +kernel

theorem block2066 : Check 13 4 (many cos30 30 14 2 (many cos30 30 15 2 start))
    3129127432909957548922 2617912729244302527798 2207866191215944604032 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 4 (many cos30 30 14 2 (many cos30 30 15 2 start))
      (fun i => ([1070853598066305396618, 176147755052668777208, 23479086143323150142, 2557635318342209330, 234337299724727042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2067.1
    · exact block2073.1
    · exact block2074.1
    · exact block2075.1
    · exact block2076.1
  · refine merge cos30 30 (charge 832 3 2) 12 4 (many cos30 30 14 2 (many cos30 30 15 2 start))
      (fun i => ([931423524120905638614, 147501904513145856904, 18538121476749369242, 1848793782050113656, 149853284415095947] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2067.2.1
    · exact block2073.2.1
    · exact block2074.2.1
    · exact block2075.2.1
    · exact block2076.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 4 (many cos30 30 14 2 (many cos30 30 15 2 start))
      (fun i => ([814553884963245172936, 124349597727279727330, 14748146211027313119, 1344586625200210310, 95827710212460480] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2067.2.2
    · exact block2073.2.2
    · exact block2074.2.2
    · exact block2075.2.2
    · exact block2076.2.2


theorem block2077 : Check 13 3 (many cos30 30 14 3 (many cos30 30 15 2 start))
    389282428023214498981 312137109577872640988 252667916169386548229 := by decide +kernel

theorem block2078 : Check 13 2 (many cos30 30 14 4 (many cos30 30 15 2 start))
    41230719426839291298 31037419930503601718 23600974807380484966 := by decide +kernel

theorem block2079 : Check 13 1 (many cos30 30 14 5 (many cos30 30 15 2 start))
    3730944349933396854 2563719140802552813 1775389414863959589 := by decide +kernel

theorem block2080 : Check 13 0 (many cos30 30 14 6 (many cos30 30 15 2 start))
    293178897313186690 177986012640080221 108053550190121162 := by decide +kernel

theorem block1914 : Check 14 6 (many cos30 30 15 2 start)
    737272735476007039456827 640879146513695785080387 562915648338938539157111 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 13 6 (many cos30 30 15 2 start)
      (fun i => ([205022119967551142414059, 22632275301923953184570, 3129127432909957548922, 389282428023214498981, 41230719426839291298, 3730944349933396854, 293178897313186690] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1915.1
    · exact block2030.1
    · exact block2066.1
    · exact block2077.1
    · exact block2078.1
    · exact block2079.1
    · exact block2080.1
  · refine merge cos30 30 (charge 832 3 2) 13 6 (many cos30 30 15 2 start)
      (fun i => ([190211847969337468552287, 19641499274506385217965, 2617912729244302527798, 312137109577872640988, 31037419930503601718, 2563719140802552813, 177986012640080221] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1915.2.1
    · exact block2030.2.1
    · exact block2066.2.1
    · exact block2077.2.1
    · exact block2078.2.1
    · exact block2079.2.1
    · exact block2080.2.1
  · refine merge cos30 30 (charge 832 3 3) 13 6 (many cos30 30 15 2 start)
      (fun i => ([177920141333668410496747, 17173720399714520026209, 2207866191215944604032, 252667916169386548229, 23600974807380484966, 1775389414863959589, 108053550190121162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block1915.2.2
    · exact block2030.2.2
    · exact block2066.2.2
    · exact block2077.2.2
    · exact block2078.2.2
    · exact block2079.2.2
    · exact block2080.2.2


theorem block2087 : Check 8 5 (many cos30 30 9 0 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))))
    134934420423477878209 135065162505750171870 135223197290393570417 := by decide +kernel

theorem block2088 : Check 8 4 (many cos30 30 9 1 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))))
    11187494555921538384 11377629963400454857 11571690848416891880 := by decide +kernel

theorem block2089 : Check 8 3 (many cos30 30 9 2 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))))
    1393617791817306010 1419754630766569722 1446407109215735103 := by decide +kernel

theorem block2090 : Check 8 2 (many cos30 30 9 3 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))))
    94930764840134816 96610826232200394 98321081930438955 := by decide +kernel

theorem block2091 : Check 8 1 (many cos30 30 9 4 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))))
    1805685318696311 1819655352410850 1833840375383481 := by decide +kernel

theorem block2092 : Check 8 0 (many cos30 30 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))))
    593367694339552 580058355352265 567047547117440 := by decide +kernel

theorem block2086 : Check 9 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
    310311981434310858273 313524647764557681320 316826929449165446297 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
      (fun i => ([134934420423477878209, 11187494555921538384, 1393617791817306010, 94930764840134816, 1805685318696311, 593367694339552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2087.1
    · exact block2088.1
    · exact block2089.1
    · exact block2090.1
    · exact block2091.1
    · exact block2092.1
  · refine merge cos30 30 (charge 832 3 2) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
      (fun i => ([135065162505750171870, 11377629963400454857, 1419754630766569722, 96610826232200394, 1819655352410850, 580058355352265] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2087.2.1
    · exact block2088.2.1
    · exact block2089.2.1
    · exact block2090.2.1
    · exact block2091.2.1
    · exact block2092.2.1
  · refine merge cos30 30 (charge 832 3 3) 8 5 (many cos30 30 10 0 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
      (fun i => ([135223197290393570417, 11571690848416891880, 1446407109215735103, 98321081930438955, 1833840375383481, 567047547117440] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2087.2.2
    · exact block2088.2.2
    · exact block2089.2.2
    · exact block2090.2.2
    · exact block2091.2.2
    · exact block2092.2.2


theorem block2093 : Check 9 4 (many cos30 30 10 1 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
    22061735421089938145 22416894078100333161 22778425554100677673 := by decide +kernel

theorem block2094 : Check 9 3 (many cos30 30 10 2 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
    1194321148688607620 1204671220610785794 1215372089252949935 := by decide +kernel

theorem block2095 : Check 9 2 (many cos30 30 10 3 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
    113981204460908544 109561342934864840 105368068333773597 := by decide +kernel

theorem block2096 : Check 9 1 (many cos30 30 10 4 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
    50760921468634324 47570978432852750 44604701104605224 := by decide +kernel

theorem block2097 : Check 9 0 (many cos30 30 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))))
    13761684951683551 12338063359469027 11061712864139444 := by decide +kernel

theorem block2085 : Check 10 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
    592321925585571847595 598845841106912860754 605577864927012988315 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
      (fun i => ([310311981434310858273, 22061735421089938145, 1194321148688607620, 113981204460908544, 50760921468634324, 13761684951683551] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2086.1
    · exact block2093.1
    · exact block2094.1
    · exact block2095.1
    · exact block2096.1
    · exact block2097.1
  · refine merge cos30 30 (charge 832 3 2) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
      (fun i => ([313524647764557681320, 22416894078100333161, 1204671220610785794, 109561342934864840, 47570978432852750, 12338063359469027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2086.2.1
    · exact block2093.2.1
    · exact block2094.2.1
    · exact block2095.2.1
    · exact block2096.2.1
    · exact block2097.2.1
  · refine merge cos30 30 (charge 832 3 3) 9 5 (many cos30 30 11 0 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
      (fun i => ([316826929449165446297, 22778425554100677673, 1215372089252949935, 105368068333773597, 44604701104605224, 11061712864139444] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2086.2.2
    · exact block2093.2.2
    · exact block2094.2.2
    · exact block2095.2.2
    · exact block2096.2.2
    · exact block2097.2.2


theorem block2098 : Check 10 4 (many cos30 30 11 1 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
    32890392180929133624 32526606394277527572 32210301119068056104 := by decide +kernel

theorem block2099 : Check 10 3 (many cos30 30 11 2 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
    5601121716471092373 5235401677962328518 4900771319360150286 := by decide +kernel

theorem block2100 : Check 10 2 (many cos30 30 11 3 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
    1712438519472354519 1554485453792527490 1413635217924148086 := by decide +kernel

theorem block2101 : Check 10 1 (many cos30 30 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
    369982000914623160 320248079303290745 277710473857983562 := by decide +kernel

theorem block2102 : Check 10 0 (many cos30 30 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))))
    57441519270790909 45971360834997228 36791610734714089 := by decide +kernel

theorem block2084 : Check 11 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    1313702486301330402163 1284977738362566647290 1260196715778180943483 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
      (fun i => ([592321925585571847595, 32890392180929133624, 5601121716471092373, 1712438519472354519, 369982000914623160, 57441519270790909] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2085.1
    · exact block2098.1
    · exact block2099.1
    · exact block2100.1
    · exact block2101.1
    · exact block2102.1
  · refine merge cos30 30 (charge 832 3 2) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
      (fun i => ([598845841106912860754, 32526606394277527572, 5235401677962328518, 1554485453792527490, 320248079303290745, 45971360834997228] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2085.2.1
    · exact block2098.2.1
    · exact block2099.2.1
    · exact block2100.2.1
    · exact block2101.2.1
    · exact block2102.2.1
  · refine merge cos30 30 (charge 832 3 3) 10 5 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
      (fun i => ([605577864927012988315, 32210301119068056104, 4900771319360150286, 1413635217924148086, 277710473857983562, 36791610734714089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2085.2.2
    · exact block2098.2.2
    · exact block2099.2.2
    · exact block2100.2.2
    · exact block2101.2.2
    · exact block2102.2.2


theorem block2103 : Check 11 4 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    181692960260481773711 166633068355109368099 153299489234445748925 := by decide +kernel

theorem block2104 : Check 11 3 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    42662337994365366574 37834796931765957112 33670350414451159348 := by decide +kernel

theorem block2105 : Check 11 2 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    8122721888098280627 6897381484333603246 5882140105037200108 := by decide +kernel

theorem block2106 : Check 11 1 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    1172028435038968037 926853885720905967 735767449402346107 := by decide +kernel

theorem block2107 : Check 11 0 (many cos30 30 12 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    134483859532357241 95731545728669470 68145938698281627 := by decide +kernel

theorem block2083 : Check 12 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))
    5585009118036778127065 5093702538251976772840 4671618899094193515917 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))
      (fun i => ([1313702486301330402163, 181692960260481773711, 42662337994365366574, 8122721888098280627, 1172028435038968037, 134483859532357241] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2084.1
    · exact block2103.1
    · exact block2104.1
    · exact block2105.1
    · exact block2106.1
    · exact block2107.1
  · refine merge cos30 30 (charge 832 3 2) 11 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))
      (fun i => ([1284977738362566647290, 166633068355109368099, 37834796931765957112, 6897381484333603246, 926853885720905967, 95731545728669470] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2084.2.1
    · exact block2103.2.1
    · exact block2104.2.1
    · exact block2105.2.1
    · exact block2106.2.1
    · exact block2107.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 5 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 3 start)))
      (fun i => ([1260196715778180943483, 153299489234445748925, 33670350414451159348, 5882140105037200108, 735767449402346107, 68145938698281627] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2084.2.2
    · exact block2103.2.2
    · exact block2104.2.2
    · exact block2105.2.2
    · exact block2106.2.2
    · exact block2107.2.2


theorem block2109 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    241794981667834801812 219645498105222500072 200146922804351372218 := by decide +kernel

theorem block2110 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    55365240278322884712 48741756829616409848 43076727656704989832 := by decide +kernel

theorem block2111 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    9876945651413914683 8294060330197343436 6997556455100153963 := by decide +kernel

theorem block2112 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    1356746311717781963 1056563250121810756 826141616442870503 := by decide +kernel

theorem block2113 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start))))
    150362486792554641 104988210020039556 73306344410351467 := by decide +kernel

theorem block2108 : Check 12 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start)))
    967585281292001728972 844126836031108598408 740311532217132465554 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start)))
      (fun i => ([241794981667834801812, 55365240278322884712, 9876945651413914683, 1356746311717781963, 150362486792554641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2109.1
    · exact block2110.1
    · exact block2111.1
    · exact block2112.1
    · exact block2113.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start)))
      (fun i => ([219645498105222500072, 48741756829616409848, 8294060330197343436, 1056563250121810756, 104988210020039556] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2109.2.1
    · exact block2110.2.1
    · exact block2111.2.1
    · exact block2112.2.1
    · exact block2113.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 3 start)))
      (fun i => ([200146922804351372218, 43076727656704989832, 6997556455100153963, 826141616442870503, 73306344410351467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2109.2.2
    · exact block2110.2.2
    · exact block2111.2.2
    · exact block2112.2.2
    · exact block2113.2.2


theorem block2114 : Check 12 3 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 3 start)))
    162118162685158858042 136265627420732768392 115283990521767616867 := by decide +kernel

theorem block2115 : Check 12 2 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 3 start)))
    22018485478076169349 17477927445565596960 13976266054596543025 := by decide +kernel

theorem block2116 : Check 12 1 (many cos30 30 13 4 (many cos30 30 14 0 (many cos30 30 15 3 start)))
    2433705972282559955 1771527790350577410 1297259229777279583 := by decide +kernel

theorem block2117 : Check 12 0 (many cos30 30 13 5 (many cos30 30 14 0 (many cos30 30 15 3 start)))
    225423457146086798 145376301736784358 93753637594903897 := by decide +kernel

theorem block2082 : Check 13 5 (many cos30 30 14 0 (many cos30 30 15 3 start))
    23708977305020522860321 20530204455921244541656 17910975981289165579481 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 5 (many cos30 30 14 0 (many cos30 30 15 3 start))
      (fun i => ([5585009118036778127065, 967585281292001728972, 162118162685158858042, 22018485478076169349, 2433705972282559955, 225423457146086798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2083.1
    · exact block2108.1
    · exact block2114.1
    · exact block2115.1
    · exact block2116.1
    · exact block2117.1
  · refine merge cos30 30 (charge 832 3 2) 12 5 (many cos30 30 14 0 (many cos30 30 15 3 start))
      (fun i => ([5093702538251976772840, 844126836031108598408, 136265627420732768392, 17477927445565596960, 1771527790350577410, 145376301736784358] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2083.2.1
    · exact block2108.2.1
    · exact block2114.2.1
    · exact block2115.2.1
    · exact block2116.2.1
    · exact block2117.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 5 (many cos30 30 14 0 (many cos30 30 15 3 start))
      (fun i => ([4671618899094193515917, 740311532217132465554, 115283990521767616867, 13976266054596543025, 1297259229777279583, 93753637594903897] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2083.2.2
    · exact block2108.2.2
    · exact block2114.2.2
    · exact block2115.2.2
    · exact block2116.2.2
    · exact block2117.2.2


theorem block2120 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start))))
    292305691200182760109 264269471327262378531 239686830075252424540 := by decide +kernel

theorem block2121 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start))))
    64952690815495193549 56908215364795222904 50065786534881687739 := by decide +kernel

theorem block2122 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start))))
    11128465805281879554 9276868377076481479 7771544854340224781 := by decide +kernel

theorem block2123 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start))))
    1483798677206124456 1144059369268547625 885828718869280421 := by decide +kernel

theorem block2124 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start))))
    161008087471157798 111040502654624308 76579962059361538 := by decide +kernel

theorem block2119 : Check 12 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start)))
    1129068084121043925157 980566583154527230187 856301997255238079276 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start)))
      (fun i => ([292305691200182760109, 64952690815495193549, 11128465805281879554, 1483798677206124456, 161008087471157798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2120.1
    · exact block2121.1
    · exact block2122.1
    · exact block2123.1
    · exact block2124.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start)))
      (fun i => ([264269471327262378531, 56908215364795222904, 9276868377076481479, 1144059369268547625, 111040502654624308] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2120.2.1
    · exact block2121.2.1
    · exact block2122.2.1
    · exact block2123.2.1
    · exact block2124.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 0 (many cos30 30 14 1 (many cos30 30 15 3 start)))
      (fun i => ([239686830075252424540, 50065786534881687739, 7771544854340224781, 885828718869280421, 76579962059361538] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2120.2.2
    · exact block2121.2.2
    · exact block2122.2.2
    · exact block2123.2.2
    · exact block2124.2.2


theorem block2125 : Check 12 3 (many cos30 30 13 1 (many cos30 30 14 1 (many cos30 30 15 3 start)))
    183874646894058107027 153667747445035490167 129306750352459528155 := by decide +kernel

theorem block2126 : Check 12 2 (many cos30 30 13 2 (many cos30 30 14 1 (many cos30 30 15 3 start)))
    24270176100793515404 19108997148790230383 15161274612780637187 := by decide +kernel

theorem block2127 : Check 12 1 (many cos30 30 13 3 (many cos30 30 14 1 (many cos30 30 15 3 start)))
    2623926936385941841 1889789329822155905 1369467576472755224 := by decide +kernel

theorem block2128 : Check 12 0 (many cos30 30 13 4 (many cos30 30 14 1 (many cos30 30 15 3 start)))
    239061179843327977 152201454161300775 96901063836446497 := by decide +kernel

theorem block2118 : Check 13 4 (many cos30 30 14 1 (many cos30 30 15 3 start))
    3270340126534396537613 2731432976106666482075 2299999970250160908124 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 4 (many cos30 30 14 1 (many cos30 30 15 3 start))
      (fun i => ([1129068084121043925157, 183874646894058107027, 24270176100793515404, 2623926936385941841, 239061179843327977] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2119.1
    · exact block2125.1
    · exact block2126.1
    · exact block2127.1
    · exact block2128.1
  · refine merge cos30 30 (charge 832 3 2) 12 4 (many cos30 30 14 1 (many cos30 30 15 3 start))
      (fun i => ([980566583154527230187, 153667747445035490167, 19108997148790230383, 1889789329822155905, 152201454161300775] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2119.2.1
    · exact block2125.2.1
    · exact block2126.2.1
    · exact block2127.2.1
    · exact block2128.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 4 (many cos30 30 14 1 (many cos30 30 15 3 start))
      (fun i => ([856301997255238079276, 129306750352459528155, 15161274612780637187, 1369467576472755224, 96901063836446497] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2119.2.2
    · exact block2125.2.2
    · exact block2126.2.2
    · exact block2127.2.2
    · exact block2128.2.2


theorem block2129 : Check 13 3 (many cos30 30 14 2 (many cos30 30 15 3 start))
    403678039051460855354 322959993840247769660 260884990488283783184 := by decide +kernel

theorem block2130 : Check 13 2 (many cos30 30 14 3 (many cos30 30 15 3 start))
    42441467057420306822 31853333866546639170 24151976457645087776 := by decide +kernel

theorem block2131 : Check 13 1 (many cos30 30 14 4 (many cos30 30 15 3 start))
    3817589569360234331 2613346260104369421 1803041768751322811 := by decide +kernel

theorem block2132 : Check 13 0 (many cos30 30 14 5 (many cos30 30 15 3 start))
    298587306581772028 180457637700902280 109063440698112092 := by decide +kernel

theorem block2081 : Check 14 5 (many cos30 30 15 3 start)
    76269779456375982447747 63526043025136329709046 53426266791536178421985 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 13 5 (many cos30 30 15 3 start)
      (fun i => ([23708977305020522860321, 3270340126534396537613, 403678039051460855354, 42441467057420306822, 3817589569360234331, 298587306581772028] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2082.1
    · exact block2118.1
    · exact block2129.1
    · exact block2130.1
    · exact block2131.1
    · exact block2132.1
  · refine merge cos30 30 (charge 832 3 2) 13 5 (many cos30 30 15 3 start)
      (fun i => ([20530204455921244541656, 2731432976106666482075, 322959993840247769660, 31853333866546639170, 2613346260104369421, 180457637700902280] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2082.2.1
    · exact block2118.2.1
    · exact block2129.2.1
    · exact block2130.2.1
    · exact block2131.2.1
    · exact block2132.2.1
  · refine merge cos30 30 (charge 832 3 3) 13 5 (many cos30 30 15 3 start)
      (fun i => ([17910975981289165579481, 2299999970250160908124, 260884990488283783184, 24151976457645087776, 1803041768751322811, 109063440698112092] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2082.2.2
    · exact block2118.2.2
    · exact block2129.2.2
    · exact block2130.2.2
    · exact block2131.2.2
    · exact block2132.2.2


theorem block2136 : Check 11 4 (many cos30 30 12 0 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start))))
    312170777713107739577 281818800317910782001 255242976263256300689 := by decide +kernel

theorem block2137 : Check 11 3 (many cos30 30 12 1 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start))))
    68535189528287417081 59946164863378877233 52654545504986131889 := by decide +kernel

theorem block2138 : Check 11 2 (many cos30 30 12 2 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start))))
    11583335316032735847 9631437881727049104 8048675684792920745 := by decide +kernel

theorem block2139 : Check 11 1 (many cos30 30 12 3 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start))))
    1529144230649698834 1174966152351122918 906675686814381936 := by decide +kernel

theorem block2140 : Check 11 0 (many cos30 30 12 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start))))
    164759302109748970 113145239279789420 77700287678769579 := by decide +kernel

theorem block2135 : Check 12 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start)))
    1190021105738739082761 1031951869090103542457 899904383319095988897 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 11 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start)))
      (fun i => ([312170777713107739577, 68535189528287417081, 11583335316032735847, 1529144230649698834, 164759302109748970] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2136.1
    · exact block2137.1
    · exact block2138.1
    · exact block2139.1
    · exact block2140.1
  · refine merge cos30 30 (charge 832 3 2) 11 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start)))
      (fun i => ([281818800317910782001, 59946164863378877233, 9631437881727049104, 1174966152351122918, 113145239279789420] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2136.2.1
    · exact block2137.2.1
    · exact block2138.2.1
    · exact block2139.2.1
    · exact block2140.2.1
  · refine merge cos30 30 (charge 832 3 3) 11 4 (many cos30 30 13 0 (many cos30 30 14 0 (many cos30 30 15 4 start)))
      (fun i => ([255242976263256300689, 52654545504986131889, 8048675684792920745, 906675686814381936, 77700287678769579] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2136.2.2
    · exact block2137.2.2
    · exact block2138.2.2
    · exact block2139.2.2
    · exact block2140.2.2


theorem block2141 : Check 12 3 (many cos30 30 13 1 (many cos30 30 14 0 (many cos30 30 15 4 start)))
    191848271401152744679 160011241905789717877 134391640260951223356 := by decide +kernel

theorem block2142 : Check 12 2 (many cos30 30 13 2 (many cos30 30 14 0 (many cos30 30 15 4 start)))
    25079294073872873697 19690312798752962660 15580035258052047973 := by decide +kernel

theorem block2143 : Check 12 1 (many cos30 30 13 3 (many cos30 30 14 0 (many cos30 30 15 4 start)))
    2691315658722790306 1931222238437668640 1394449184082180111 := by decide +kernel

theorem block2144 : Check 12 0 (many cos30 30 13 4 (many cos30 30 14 0 (many cos30 30 15 4 start)))
    243842332674175205 154561255983095784 97969788875802171 := by decide +kernel

theorem block2134 : Check 13 4 (many cos30 30 14 0 (many cos30 30 15 4 start))
    3416733913122826101993 2848881403232227318337 2395148242112597525385 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 12 4 (many cos30 30 14 0 (many cos30 30 15 4 start))
      (fun i => ([1190021105738739082761, 191848271401152744679, 25079294073872873697, 2691315658722790306, 243842332674175205] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2135.1
    · exact block2141.1
    · exact block2142.1
    · exact block2143.1
    · exact block2144.1
  · refine merge cos30 30 (charge 832 3 2) 12 4 (many cos30 30 14 0 (many cos30 30 15 4 start))
      (fun i => ([1031951869090103542457, 160011241905789717877, 19690312798752962660, 1931222238437668640, 154561255983095784] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2135.2.1
    · exact block2141.2.1
    · exact block2142.2.1
    · exact block2143.2.1
    · exact block2144.2.1
  · refine merge cos30 30 (charge 832 3 3) 12 4 (many cos30 30 14 0 (many cos30 30 15 4 start))
      (fun i => ([899904383319095988897, 134391640260951223356, 15580035258052047973, 1394449184082180111, 97969788875802171] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2135.2.2
    · exact block2141.2.2
    · exact block2142.2.2
    · exact block2143.2.2
    · exact block2144.2.2


theorem block2145 : Check 13 3 (many cos30 30 14 1 (many cos30 30 15 4 start))
    418458664546215562283 334034681960178057829 269265159572810469324 := by decide +kernel

theorem block2146 : Check 13 2 (many cos30 30 14 2 (many cos30 30 15 4 start))
    43676232980720353778 32681532546731284404 24708507747313680166 := by decide +kernel

theorem block2147 : Check 13 1 (many cos30 30 14 3 (many cos30 30 15 4 start))
    3905514077756337754 2663402800729874491 1830737314773657347 := by decide +kernel

theorem block2148 : Check 13 0 (many cos30 30 14 4 (many cos30 30 15 4 start))
    304055306582096547 182938343783556354 110066941447162463 := by decide +kernel

theorem block2133 : Check 14 4 (many cos30 30 15 4 start)
    7942474156423355443809 6393671543159095492041 5202618369766521238473 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 13 4 (many cos30 30 15 4 start)
      (fun i => ([3416733913122826101993, 418458664546215562283, 43676232980720353778, 3905514077756337754, 304055306582096547] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2134.1
    · exact block2145.1
    · exact block2146.1
    · exact block2147.1
    · exact block2148.1
  · refine merge cos30 30 (charge 832 3 2) 13 4 (many cos30 30 15 4 start)
      (fun i => ([2848881403232227318337, 334034681960178057829, 32681532546731284404, 2663402800729874491, 182938343783556354] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2134.2.1
    · exact block2145.2.1
    · exact block2146.2.1
    · exact block2147.2.1
    · exact block2148.2.1
  · refine merge cos30 30 (charge 832 3 3) 13 4 (many cos30 30 15 4 start)
      (fun i => ([2395148242112597525385, 269265159572810469324, 24708507747313680166, 1830737314773657347, 110066941447162463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2134.2.2
    · exact block2145.2.2
    · exact block2146.2.2
    · exact block2147.2.2
    · exact block2148.2.2


theorem block2149 : Check 14 3 (many cos30 30 15 5 start)
    753654820069520026062 580545313519888914102 452621454708139843813 := by decide +kernel

theorem block2150 : Check 14 2 (many cos30 30 15 6 start)
    63820349185810374435 46185634802261120207 33830958297570816649 := by decide +kernel

theorem block2151 : Check 14 1 (many cos30 30 15 7 start)
    4818673985356481445 3196975152264804045 2140104785359957602 := by decide +kernel

theorem block2152 : Check 14 0 (many cos30 30 15 8 start)
    326526821424615736 192947677399148687 114014542668498231 := by decide +kernel

theorem block1 : Check 15 8 start
    1115534760165571006770693790 1538662435142772802562204165 2756604677779818981501720581 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos30 30 (charge 832 3 1) 14 8 start
      (fun i => ([991860940276032226752274352, 12269883992510511615884609, 737272735476007039456827, 76269779456375982447747, 7942474156423355443809, 753654820069520026062, 63820349185810374435, 4818673985356481445, 326526821424615736] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2.1
    · exact block1410.1
    · exact block1914.1
    · exact block2081.1
    · exact block2133.1
    · exact block2149.1
    · exact block2150.1
    · exact block2151.1
    · exact block2152.1
  · refine merge cos30 30 (charge 832 3 2) 14 8 start
      (fun i => ([1420135667434549478689454048, 12067913335541324766776660, 640879146513695785080387, 63526043025136329709046, 6393671543159095492041, 580545313519888914102, 46185634802261120207, 3196975152264804045, 192947677399148687] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2.2.1
    · exact block1410.2.1
    · exact block1914.2.1
    · exact block2081.2.1
    · exact block2133.2.1
    · exact block2149.2.1
    · exact block2150.2.1
    · exact block2151.2.1
    · exact block2152.2.1
  · refine merge cos30 30 (charge 832 3 3) 14 8 start
      (fun i => ([2640523438326246851156953936, 12117154471340419425970565, 562915648338938539157111, 53426266791536178421985, 5202618369766521238473, 452621454708139843813, 33830958297570816649, 2140104785359957602, 114014542668498231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2.2.2
    · exact block1410.2.2
    · exact block1914.2.2
    · exact block2081.2.2
    · exact block2133.2.2
    · exact block2149.2.2
    · exact block2150.2.2
    · exact block2151.2.2
    · exact block2152.2.2


theorem checked : Sums8 := by
  have h := total_le (P := 30) (t := 14) (by decide)
    (by decide : 0 < 832) (by decide : 3 = 3 ∨ 3 = 4) 8
  exact ⟨(h 1 cos30).trans_eq block1.1, (h 2 cos30).trans_eq block1.2.1,
    (h 3 cos30).trans_eq block1.2.2⟩

end C710.BallCount.Grid.Fast.Ball8
