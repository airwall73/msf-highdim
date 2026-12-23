module

public import Insertion.Checked7.Part02

@[expose] public section

namespace C710.BallCount.Grid.Fast.Ball7
open Finset

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem block3023 : Check 11 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
    2586862622634942373452 2576700671184211135514 2569169378819605837069 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([1937963580916995126774, 59092135911687150419, 1330716041276900277, 49408493570012659, 9530795096342872, 1059308021602779] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3024.1
    · exact block3037.1
    · exact block3038.1
    · exact block3039.1
    · exact block3040.1
    · exact block3041.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([1938793798175109332626, 58041024579675668408, 1316639726394058161, 50204436200592914, 9746777614521445, 1091907855426364] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3024.2.1
    · exact block3037.2.1
    · exact block3038.2.1
    · exact block3039.2.1
    · exact block3040.2.1
    · exact block3041.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([1942045525938013147441, 57009617692599603914, 1302822467128531477, 51016546317823766, 9967965187775589, 1125510937732594] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3024.2.2
    · exact block3037.2.2
    · exact block3038.2.2
    · exact block3039.2.2
    · exact block3040.2.2
    · exact block3041.2.2


theorem block3022 : Check 12 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
    3221018030874268445340 3204530500890169990158 3190846859449961783299 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([2586862622634942373452, 55937317256919379132, 1487007033112133913, 173586268040244399, 17305763522051192, 955994395727399] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3023.1
    · exact block3042.1
    · exact block3043.1
    · exact block3044.1
    · exact block3045.1
    · exact block3046.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([2576700671184211135514, 55206738821492146470, 1502827328779492253, 177454634825314363, 17768650567327874, 983922138947527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3023.2.1
    · exact block3042.2.1
    · exact block3043.2.1
    · exact block3044.2.1
    · exact block3045.2.1
    · exact block3046.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 13 1 (many cos48 48 20 1 start))
      (fun i => ([2569169378819605837069, 54490727744368123959, 1519124162395309206, 181416228853198808, 18244163485188808, 1012665743479035] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3023.2.2
    · exact block3042.2.2
    · exact block3043.2.2
    · exact block3044.2.2
    · exact block3045.2.2
    · exact block3046.2.2


theorem block3047 : Check 12 4 (many cos48 48 13 2 (many cos48 48 20 1 start))
    61137155112663123244 61036575920118345603 60952967794581109044 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 2 (many cos48 48 20 1 start))
      (fun i => ([43375845451763445364, 1563055941990708555, 195636999399233828, 17135450231131031, 827483249762786] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3048.1
    · exact block3049.1
    · exact block3050.1
    · exact block3051.1
    · exact block3052.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 2 (many cos48 48 20 1 start))
      (fun i => ([42965788807999191147, 1586791937942116153, 200003515456787980, 17586500762142602, 849950826921903] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3048.2.1
    · exact block3049.2.1
    · exact block3050.2.1
    · exact block3051.2.1
    · exact block3052.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 2 (many cos48 48 20 1 start))
      (fun i => ([42565251793172178836, 1611096559676555811, 204474515567901739, 18049584230463123, 873028437001378] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3048.2.2
    · exact block3049.2.2
    · exact block3050.2.2
    · exact block3051.2.2
    · exact block3052.2.2


theorem block2949 : Check 13 6 (many cos48 48 20 1 start)
    430264406074866612170161 473630900778242086755937 525995617113567038829234 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 6 (many cos48 48 20 1 start)
      (fun i => ([387355456211917133350689, 3221018030874268445340, 61137155112663123244, 3226111383527404104, 289599589855444593, 14613646390226551, 260041591487875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2950.1
    · exact block3022.1
    · exact block3047.1
    · exact block3053.1
    · exact block3054.1
    · exact block3055.1
    · exact block3056.1
  · refine merge cos48 48 (charge 2240 4 2) 12 6 (many cos48 48 20 1 start)
      (fun i => ([430913897174762040580837, 3204530500890169990158, 61036575920118345603, 3290542008824664535, 296121446877832800, 14949346029025061, 263976417289808] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2950.2.1
    · exact block3022.2.1
    · exact block3047.2.1
    · exact block3053.2.1
    · exact block3054.2.1
    · exact block3055.2.1
    · exact block3056.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 6 (many cos48 48 20 1 start)
      (fun i => ([483435618844941376706670, 3190846859449961783299, 60952967794581109044, 3356458910618830081, 302796226763575079, 15292798431619567, 267970783006118] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2950.2.2
    · exact block3022.2.2
    · exact block3047.2.2
    · exact block3053.2.2
    · exact block3054.2.2
    · exact block3055.2.2
    · exact block3056.2.2


theorem block3061 : Check 9 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
    1080433511621075486696 1087515248491341960529 1095971177431686788745 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([691559677640221240200, 29906874917752543832, 2077566636131339776, 82574312904918173, 1194175525950286, 29383862679388] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3062.1
    · exact block3063.1
    · exact block3064.1
    · exact block3065.1
    · exact block3066.1
    · exact block3067.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([706148670240401004139, 29329021788950356055, 2037098743352649968, 81210301519908092, 1183018289987306, 29532579367665] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3062.2.1
    · exact block3063.2.1
    · exact block3064.2.1
    · exact block3065.2.1
    · exact block3066.2.1
    · exact block3067.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([721954905535804958941, 28763488092857326118, 1997428584921940470, 79869252826422753, 1171968984469639, 29682048736202] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3062.2.2
    · exact block3063.2.2
    · exact block3064.2.2
    · exact block3065.2.2
    · exact block3066.2.2
    · exact block3067.2.2


theorem block3060 : Check 10 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
    1578986142394435681468 1577194035434257132403 1576941689080228743495 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([1080433511621075486696, 43183907223793916674, 1612313727491117262, 25368171987975255, 2180739547622948, 534266029015041] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3061.1
    · exact block3068.1
    · exact block3069.1
    · exact block3070.1
    · exact block3071.1
    · exact block3072.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([1087515248491341960529, 42397255624991064501, 1587372207135936746, 25211040032644693, 2212383458694303, 545891508123042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3061.2.1
    · exact block3068.2.1
    · exact block3069.2.1
    · exact block3070.2.1
    · exact block3071.2.1
    · exact block3072.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([1095971177431686788745, 41625539974661282631, 1562829273733963111, 25056624077030616, 2244529848342188, 557769954399365] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3061.2.2
    · exact block3068.2.2
    · exact block3069.2.2
    · exact block3070.2.2
    · exact block3071.2.2
    · exact block3072.2.2


theorem block3059 : Check 11 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
    2080199688756048353176 2071113384636914657387 2063696554910843953015 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([1578986142394435681468, 45638937960874620830, 978024273624757126, 60304812237012094, 10569246671063868, 1039721725940669] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3060.1
    · exact block3073.1
    · exact block3074.1
    · exact block3075.1
    · exact block3076.1
    · exact block3077.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([1577194035434257132403, 44922556696976878900, 972117193070181508, 61370929411998824, 10814185104631261, 1071417148470902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3060.2.1
    · exact block3073.2.1
    · exact block3074.2.1
    · exact block3075.2.1
    · exact block3076.2.1
    · exact block3077.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([1576941689080228743495, 44218286242594913456, 966369538964772358, 62458549759907310, 11065091799676878, 1104078790888925] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3060.2.2
    · exact block3073.2.2
    · exact block3074.2.2
    · exact block3075.2.2
    · exact block3076.2.2
    · exact block3077.2.2


theorem block3058 : Check 12 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
    2590536136725318869802 2578492018501844257157 2568241496068126993769 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([2080199688756048353176, 43344121567969800141, 1511807874730248238, 188327921011966214, 16635774589319646, 806926633116153] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3059.1
    · exact block3078.1
    · exact block3079.1
    · exact block3080.1
    · exact block3081.1
    · exact block3082.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([2071113384636914657387, 42923142652050401697, 1533940376671944120, 192471050322608761, 17067429711074218, 828558589161865] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3059.2.1
    · exact block3078.2.1
    · exact block3079.2.1
    · exact block3080.2.1
    · exact block3081.2.1
    · exact block3082.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([2063696554910843953015, 42511581060203818813, 1556602855076461942, 196711956076988788, 17510440144894422, 850770451116192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3059.2.2
    · exact block3078.2.2
    · exact block3079.2.2
    · exact block3080.2.2
    · exact block3081.2.2
    · exact block3082.2.2


theorem block3083 : Check 12 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 20 1 start)))
    52972208340045741723 53140553054070974083 53323474103633842055 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 20 1 start)))
      (fun i => ([34109264780568937683, 1674909235465244418, 205877915503849361, 15996972643914399, 668536191075204] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3084.1
    · exact block3085.1
    · exact block3086.1
    · exact block3087.1
    · exact block3088.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 20 1 start)))
      (fun i => ([33925127060081248483, 1703799665091613694, 210385662084025800, 16400484593540114, 684829765432075] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3084.2.1
    · exact block3085.2.1
    · exact block3086.2.1
    · exact block3087.2.1
    · exact block3088.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 20 1 start)))
      (fun i => ([33747648176221598879, 1733323360179389605, 214998259445012318, 16814265379508760, 701520447034399] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3084.2.2
    · exact block3085.2.2
    · exact block3086.2.2
    · exact block3087.2.2
    · exact block3088.2.2


theorem block3057 : Check 13 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
    3279327627134028648608 3272175700916362332411 3267033863806924730055 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([2590536136725318869802, 52972208340045741723, 3393895452161888581, 279222806565856036, 12140833018504884, 140554844623273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3058.1
    · exact block3083.1
    · exact block3089.1
    · exact block3090.1
    · exact block3091.1
    · exact block3092.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([2578492018501844257157, 53140553054070974083, 3461576748367315379, 285235621328081445, 12396056769167495, 142115354243877] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3058.2.1
    · exact block3083.2.1
    · exact block3089.2.1
    · exact block3090.2.1
    · exact block3091.2.1
    · exact block3092.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 14 1 (many cos48 48 20 1 start))
      (fun i => ([2568241496068126993769, 53323474103633842055, 3530747791147137901, 291382277278184881, 12656683653221004, 143693189416528] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3058.2.2
    · exact block3083.2.2
    · exact block3089.2.2
    · exact block3090.2.2
    · exact block3091.2.2
    · exact block3092.2.2


theorem block3094 : Check 12 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
    47803601744014732324 48163090898540218398 48535996727423850603 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
      (fun i => ([27687252285716510020, 1824603139685914518, 210338717303410282, 14475761976547078, 510671392472056] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3095.1
    · exact block3096.1
    · exact block3097.1
    · exact block3098.1
    · exact block3099.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
      (fun i => ([27664753108361425678, 1857495914063088442, 214823120424543164, 14820970754850819, 521532708113940] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3095.2.1
    · exact block3096.2.1
    · exact block3097.2.1
    · exact block3098.2.1
    · exact block3099.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
      (fun i => ([27647499569354677267, 1891074698364848850, 219408121584879553, 15174457894890550, 532625029798479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3095.2.2
    · exact block3096.2.2
    · exact block3097.2.2
    · exact block3098.2.2
    · exact block3099.2.2


theorem block3093 : Check 13 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
    82573577252749158388 83615849630380427558 84685867309210906139 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
      (fun i => ([47803601744014732324, 3523277045316839376, 261463489275832462, 9617852393960441, 54007935812366] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3094.1
    · exact block3100.1
    · exact block3101.1
    · exact block3102.1
    · exact block3103.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
      (fun i => ([48163090898540218398, 3591889542137877753, 266799112504503446, 9799801032471128, 54378849376771] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3094.2.1
    · exact block3100.2.1
    · exact block3101.2.1
    · exact block3102.2.1
    · exact block3103.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 2 (many cos48 48 20 1 start))
      (fun i => ([48535996727423850603, 3661943679574067144, 272246575103708130, 9985228304404264, 54752310286676] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3094.2.2
    · exact block3100.2.2
    · exact block3101.2.2
    · exact block3102.2.2
    · exact block3103.2.2


theorem block2948 : Check 14 6 (many cos48 48 20 1 start)
    475441642538845453790065 518801162900331092401453 571185011947440568947434 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 6 (many cos48 48 20 1 start)
      (fun i => ([430264406074866612170161, 3279327627134028648608, 82573577252749158388, 5097266351523042020, 227867989112515079, 3279360100031512, 152069307061576] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2949.1
    · exact block3057.1
    · exact block3093.1
    · exact block3104.1
    · exact block3105.1
    · exact block3106.1
    · exact block3107.1
  · refine merge cos48 48 (charge 2240 4 2) 13 6 (many cos48 48 20 1 start)
      (fun i => ([473630900778242086755937, 3272175700916362332411, 83615849630380427558, 5193204085126795090, 231848576502983578, 3316666590191567, 150332867374205] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2949.2.1
    · exact block3057.2.1
    · exact block3093.2.1
    · exact block3104.2.1
    · exact block3105.2.1
    · exact block3106.2.1
    · exact block3107.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 6 (many cos48 48 20 1 start)
      (fun i => ([525995617113567038829234, 3267033863806924730055, 84685867309210906139, 5291042638588669942, 235900178665901563, 3354443455284344, 148616255637958] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2949.2.2
    · exact block3057.2.2
    · exact block3093.2.2
    · exact block3104.2.2
    · exact block3105.2.2
    · exact block3106.2.2
    · exact block3107.2.2


theorem block3113 : Check 9 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
    894558196131016155741 898897417367840227511 904153798501215203025 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([572152070195603661087, 25189085393303673567, 1644803526453405421, 58385702966606241, 628436021908289, 62494536199367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3114.1
    · exact block3115.1
    · exact block3116.1
    · exact block3117.1
    · exact block3118.1
    · exact block3119.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([582155301555786078333, 24743741650391788357, 1616207423215244059, 57555422767484312, 624424438713203, 62956344709439] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3114.2.1
    · exact block3115.2.1
    · exact block3116.2.1
    · exact block3117.2.1
    · exact block3118.2.1
    · exact block3119.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([592968836886318285745, 24306972644306798856, 1588114789634925724, 56737232685253347, 620443518828824, 63421565791440] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3114.2.2
    · exact block3115.2.2
    · exact block3116.2.2
    · exact block3117.2.2
    · exact block3118.2.2
    · exact block3119.2.2


theorem block3112 : Check 10 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
    1289316112408573023571 1287367986615147381753 1286442581064321600443 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([894558196131016155741, 34614059363661935023, 1172074520357300818, 18586576415435683, 2861292770149166, 578509118709280] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3113.1
    · exact block3120.1
    · exact block3121.1
    · exact block3122.1
    · exact block3123.1
    · exact block3124.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([898897417367840227511, 34047744546898154373, 1156393387173892202, 18576071225303449, 2904636859917227, 591613892258386] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3113.2.1
    · exact block3120.2.1
    · exact block3121.2.1
    · exact block3122.2.1
    · exact block3123.2.1
    · exact block3124.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([904153798501215203025, 33491079641170202321, 1140933486257098256, 18567376223856408, 2948701330605532, 605015523859024] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3113.2.2
    · exact block3120.2.2
    · exact block3121.2.2
    · exact block3122.2.2
    · exact block3123.2.2
    · exact block3124.2.2


theorem block3111 : Check 11 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
    1677087466447108656435 1670425581539557276871 1664867557113023275339 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([1289316112408573023571, 35059281812077607660, 767150626756766331, 69825696093517747, 10942375263024606, 970785592672337] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3112.1
    · exact block3125.1
    · exact block3126.1
    · exact block3127.1
    · exact block3128.1
    · exact block3129.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([1287367986615147381753, 34579396723846378099, 766239654939345528, 71080517512551385, 11195254229464568, 999367156594274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3112.2.1
    · exact block3125.2.1
    · exact block3126.2.1
    · exact block3127.2.1
    · exact block3128.2.1
    · exact block3129.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([1286442581064321600443, 34106897092838077536, 765447780362663172, 72360435738664411, 11454222000044512, 1028790209926838] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3112.2.2
    · exact block3125.2.2
    · exact block3126.2.2
    · exact block3127.2.2
    · exact block3128.2.2
    · exact block3129.2.2


theorem block3110 : Check 12 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
    2098344729004821484131 2090905297588915886305 2084664726141211380287 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([1677087466447108656435, 34255671710261652440, 1553629619751713364, 191527248905423994, 15158429752666408, 640824136891768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3111.1
    · exact block3130.1
    · exact block3131.1
    · exact block3132.1
    · exact block3133.1
    · exact block3134.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([1670425581539557276871, 34040456232008352841, 1579078398645639702, 195606872874931013, 15530904886067928, 656111330299302] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3111.2.1
    · exact block3130.2.1
    · exact block3131.2.1
    · exact block3132.2.1
    · exact block3133.2.1
    · exact block3134.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([1664867557113023275339, 33831725264171221534, 1605077344218210215, 199778957847657344, 15912619591120449, 671763207664299] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3111.2.2
    · exact block3130.2.2
    · exact block3131.2.2
    · exact block3132.2.2
    · exact block3133.2.2
    · exact block3134.2.2


theorem block3135 : Check 12 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
    47089528287693499644 47411063457706291706 47745372423013130170 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([27719561462172121844, 1753246701916127726, 203473670882680395, 14143097905262115, 502873502477427] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3136.1
    · exact block3137.1
    · exact block3138.1
    · exact block3139.1
    · exact block3140.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([27679161365666909466, 1784284824371156654, 207756573999946136, 14476560714541978, 513486137879903] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3136.2.1
    · exact block3137.2.1
    · exact block3138.2.1
    · exact block3139.2.1
    · exact block3140.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([27643870700331404530, 1815964075300325446, 212134422646637831, 14817931652648034, 524322742192315] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3136.2.2
    · exact block3137.2.2
    · exact block3138.2.2
    · exact block3139.2.2
    · exact block3140.2.2


theorem block3109 : Check 13 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
    2726194998715293249315 2725005881170536131309 2725206364115360313083 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([2098344729004821484131, 47089528287693499644, 3396812871335637171, 254085767088748733, 9423644780079614, 53719706406692] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3110.1
    · exact block3135.1
    · exact block3141.1
    · exact block3142.1
    · exact block3143.1
    · exact block3144.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([2090905297588915886305, 47411063457706291706, 3462092250645861063, 259206577293103732, 9600024880397943, 54087651335982] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3110.2.1
    · exact block3135.2.1
    · exact block3141.2.1
    · exact block3142.2.1
    · exact block3143.2.1
    · exact block3144.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([2084664726141211380287, 47745372423013130170, 3528727874267440207, 264433460429822517, 9779740990098607, 54458116447903] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3110.2.2
    · exact block3135.2.2
    · exact block3141.2.2
    · exact block3142.2.2
    · exact block3143.2.2
    · exact block3144.2.2


theorem block3146 : Check 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
    43897739609238081641 44349979390867920265 44814333247361310467 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([23445491983381387569, 1900320324869024515, 202005393986521064, 12370336777772723, 356549646204080] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3147.1
    · exact block3148.1
    · exact block3149.1
    · exact block3150.1
    · exact block3151.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([23520115790568211089, 1934110352825616833, 206109598276292164, 12642012994049447, 362875203386267] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3147.2.1
    · exact block3148.2.1
    · exact block3149.2.1
    · exact block3150.2.1
    · exact block3151.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([23599215907312693019, 1968569932849618874, 210300797922409149, 12919678731080606, 369312982454218] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3147.2.2
    · exact block3148.2.2
    · exact block3149.2.2
    · exact block3150.2.2
    · exact block3151.2.2


theorem block3145 : Check 13 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
    77332489200231256201 78405241135916946945 79502302673240511539 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([43897739609238081641, 3459133612531401805, 230674169323329879, 7043353063275089, 7083059827511] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3146.1
    · exact block3152.1
    · exact block3153.1
    · exact block3154.1
    · exact block3155.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([44349979390867920265, 3523150054479979044, 235034772858016995, 7159785950355534, 7100637838085] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3146.2.1
    · exact block3152.2.1
    · exact block3153.2.1
    · exact block3154.2.1
    · exact block3155.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 20 1 start)))
      (fun i => ([44814333247361310467, 3588430262941009295, 239479663547876659, 7278172032829235, 7118259471961] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3146.2.2
    · exact block3152.2.2
    · exact block3153.2.2
    · exact block3154.2.2
    · exact block3155.2.2


theorem block3108 : Check 14 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
    3702894827621256784189 3715975228465886111271 3730752978365662782145 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([2726194998715293249315, 77332489200231256201, 4713731228664189912, 183066324128458849, 2135227219336973, 298864039365957] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3109.1
    · exact block3145.1
    · exact block3156.1
    · exact block3157.1
    · exact block3158.1
    · exact block3159.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([2725005881170536131309, 78405241135916946945, 4796494266552590862, 185949657764605467, 2147271819193875, 294090855404021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3109.2.1
    · exact block3145.2.1
    · exact block3156.2.1
    · exact block3157.2.1
    · exact block3158.2.1
    · exact block3159.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 15 1 (many cos48 48 20 1 start))
      (fun i => ([2725206364115360313083, 79502302673240511539, 4880780194396417175, 188879476180731311, 2159513033023180, 289393904384606] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3109.2.2
    · exact block3145.2.2
    · exact block3156.2.2
    · exact block3157.2.2
    · exact block3158.2.2
    · exact block3159.2.2


theorem block3162 : Check 12 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
    41112809537440903601 41611585511877476219 42121287034787118247 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([20691970544115220209, 1946181069907561885, 188437392170773709, 10166156817520362, 223500237872982] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3163.1
    · exact block3164.1
    · exact block3165.1
    · exact block3166.1
    · exact block3167.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([20830143395085829811, 1979607860914265320, 192048595116435289, 10368337676033709, 226633815624889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3163.2.1
    · exact block3164.2.1
    · exact block3165.2.1
    · exact block3166.2.1
    · exact block3167.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([20972373665758133599, 2013662057959881679, 195731424791193208, 10574554034990018, 229811327600853] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3163.2.2
    · exact block3164.2.2
    · exact block3165.2.2
    · exact block3166.2.2
    · exact block3167.2.2


theorem block3161 : Check 13 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
    72532410719944867657 73576876086214099131 74642244725982468815 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([41112809537440903601, 3318307052140357472, 196651284859772873, 4795081577454757, 4457391750194] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3162.1
    · exact block3168.1
    · exact block3169.1
    · exact block3170.1
    · exact block3171.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([41611585511877476219, 3376037141600132223, 200054703209226389, 4862793322546978, 4448637039281] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3162.2.1
    · exact block3168.2.1
    · exact block3169.2.1
    · exact block3170.2.1
    · exact block3171.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([42121287034787118247, 3434830460725090074, 203518153914355555, 4931477283053824, 4439899523393] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3162.2.2
    · exact block3168.2.2
    · exact block3169.2.2
    · exact block3170.2.2
    · exact block3171.2.2


theorem block3160 : Check 14 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
    109966684834172034137 111609378133100369867 113283024318126552231 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([72532410719944867657, 4247442193061240434, 141281189214790052, 1753889999290957, 491471787810696] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3161.1
    · exact block3172.1
    · exact block3173.1
    · exact block3174.1
    · exact block3175.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([73576876086214099131, 4316385490291683124, 143244067201226062, 1745551555393895, 481428871923476] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3161.2.1
    · exact block3172.2.1
    · exact block3173.2.1
    · exact block3174.2.1
    · exact block3175.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 2 (many cos48 48 20 1 start))
      (fun i => ([74642244725982468815, 4386498358560323290, 145235389878820983, 1737434616963156, 471591176685782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3161.2.2
    · exact block3172.2.2
    · exact block3173.2.2
    · exact block3174.2.2
    · exact block3175.2.2


theorem block2947 : Check 15 6 (many cos48 48 20 1 start)
    527199547782001851643641 570824540389169753040549 623496247334642645138410 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 6 (many cos48 48 20 1 start)
      (fun i => ([475441642538845453790065, 3702894827621256784189, 109966684834172034137, 4380319312704874354, 94286453649835343, 8247761126838709, 1606446967202875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2948.1
    · exact block3108.1
    · exact block3160.1
    · exact block3176.1
    · exact block3177.1
    · exact block3178.1
    · exact block3179.1
  · refine merge cos48 48 (charge 2240 4 2) 14 6 (many cos48 48 20 1 start)
      (fun i => ([518801162900331092401453, 3715975228465886111271, 111609378133100369867, 4442374750736295148, 94540378768966963, 8038345976757733, 1547590814192692] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2948.2.1
    · exact block3108.2.1
    · exact block3160.2.1
    · exact block3176.2.1
    · exact block3177.2.1
    · exact block3178.2.1
    · exact block3179.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 6 (many cos48 48 20 1 start)
      (fun i => ([571185011947440568947434, 3730752978365662782145, 113283024318126552231, 4505396238265852741, 94812938795599921, 7834725359051868, 1490891001738955] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2948.2.2
    · exact block3108.2.2
    · exact block3160.2.2
    · exact block3176.2.2
    · exact block3177.2.2
    · exact block3178.2.2
    · exact block3179.2.2


theorem block3186 : Check 9 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    749628479245958523084 752729842288640183720 756474367964562787533 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([482641115320858503804, 21140446422006490316, 1305498609031910689, 41626556950917221, 373163908050604, 93052345039455] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3187.1
    · exact block3188.1
    · exact block3189.1
    · exact block3190.1
    · exact block3191.1
    · exact block3192.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([490009250089817664514, 20799141246012621835, 1285181039013053325, 41114449503559470, 372220891852203, 93892079413563] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3187.2.1
    · exact block3188.2.1
    · exact block3189.2.1
    · exact block3190.2.1
    · exact block3191.2.1
    · exact block3192.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([497947544032621089291, 20463802240438425953, 1265184015513893741, 40608827373090933, 371288207701578, 94739391821506] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3187.2.2
    · exact block3188.2.2
    · exact block3189.2.2
    · exact block3190.2.2
    · exact block3191.2.2
    · exact block3192.2.2


theorem block3185 : Check 10 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    1063858229602427622510 1062476948143795961162 1061806985633096111691 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([749628479245958523084, 27807266122089659729, 864777959882620819, 15987108900783931, 3352146458401243, 588447235401733] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3186.1
    · exact block3193.1
    · exact block3194.1
    · exact block3195.1
    · exact block3196.1
    · exact block3197.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([752729842288640183720, 27397816390992768105, 854816568146994513, 16058751657855056, 3403981611934038, 601892430162136] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3186.2.1
    · exact block3193.2.1
    · exact block3194.2.1
    · exact block3195.2.1
    · exact block3196.2.1
    · exact block3197.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([756474367964562787533, 26994656099293132399, 844981196863465669, 16132160819317608, 3456691262461528, 615644828782579] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3186.2.2
    · exact block3193.2.2
    · exact block3194.2.2
    · exact block3195.2.2
    · exact block3196.2.2
    · exact block3197.2.2


theorem block3184 : Check 11 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    1369448946519304572098 1365038894900117795904 1361393082141486164045 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1063858229602427622510, 27274292212771420998, 647856932657103603, 75606123763516023, 10714970951212667, 869684553134384] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3185.1
    · exact block3198.1
    · exact block3199.1
    · exact block3200.1
    · exact block3201.1
    · exact block3202.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1062476948143795961162, 26950938355957038459, 649798055729014669, 76943914826811871, 10956536954535159, 893900783846906] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3185.2.1
    · exact block3198.2.1
    · exact block3199.2.1
    · exact block3200.2.1
    · exact block3201.2.1
    · exact block3202.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1061806985633096111691, 26632205816506872813, 651842811013007558, 78307819948096957, 11203737312225448, 918791311725922] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3185.2.2
    · exact block3198.2.2
    · exact block3199.2.2
    · exact block3200.2.2
    · exact block3201.2.2
    · exact block3202.2.2


theorem block3183 : Check 12 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    1727175390080110423242 1723237874281332528996 1720140637881560104267 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1369448946519304572098, 27942634646046622392, 1562023870788800839, 184345731775129626, 13201318418740890, 480570414936012] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3184.1
    · exact block3203.1
    · exact block3204.1
    · exact block3205.1
    · exact block3206.1
    · exact block3207.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1365038894900117795904, 27853160473574103910, 1588121375353482679, 188083008977503969, 13502293378216044, 490482589899556] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3184.2.1
    · exact block3203.2.1
    · exact block3204.2.1
    · exact block3205.2.1
    · exact block3206.2.1
    · exact block3207.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1361393082141486164045, 27768493598785819083, 1614744062366977420, 191900300693821651, 13810175340613894, 500599211931531] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3184.2.2
    · exact block3203.2.2
    · exact block3204.2.2
    · exact block3205.2.2
    · exact block3206.2.2
    · exact block3207.2.2


theorem block3208 : Check 12 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
    42422446111543260030 42806245851679979887 43201023528055559474 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([23375969044890325710, 1760322313681955836, 190682981196342278, 11933598175360729, 351991679595602] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3209.1
    · exact block3210.1
    · exact block3211.1
    · exact block3212.1
    · exact block3213.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([23416884838252528591, 1790771443549658166, 194472648496741500, 12191086419176752, 358195980920869] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3209.2.1
    · exact block3210.2.1
    · exact block3211.2.1
    · exact block3212.2.1
    · exact block3213.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([23461969961003171690, 1821812921210210865, 198341047159076794, 12454153478050268, 364509640953077] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3209.2.2
    · exact block3210.2.2
    · exact block3211.2.2
    · exact block3212.2.2
    · exact block3213.2.2


theorem block3182 : Check 13 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    2299015402938259011526 2301594989067547262826 2305176351943644807511 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1727175390080110423242, 42422446111543260030, 3236617806813955640, 220014687332979667, 6867521014837800, 8212572886407] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3183.1
    · exact block3208.1
    · exact block3214.1
    · exact block3215.1
    · exact block3216.1
    · exact block3217.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1723237874281332528996, 42806245851679979887, 3295223314301912528, 224088880035432074, 6979372372871255, 8234521067735] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3183.2.1
    · exact block3208.2.1
    · exact block3214.2.1
    · exact block3215.2.1
    · exact block3216.2.1
    · exact block3217.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([1720140637881560104267, 43201023528055559474, 3354963608857803659, 228240305966903441, 7093071762146269, 8256527905792] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3183.2.2
    · exact block3208.2.2
    · exact block3214.2.2
    · exact block3215.2.2
    · exact block3216.2.2
    · exact block3217.2.2


theorem block3219 : Check 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
    40320986709620747345 40789703352909755579 41268843262684630773 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([20544232076197145449, 1879201067242610996, 184076265579439173, 10053516462504103, 225199673502655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3220.1
    · exact block3221.1
    · exact block3222.1
    · exact block3223.1
    · exact block3224.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([20667006048445796851, 1911152170075149764, 187572978273970441, 10252329968655710, 228369143155457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3220.2.1
    · exact block3221.2.1
    · exact block3222.2.1
    · exact block3223.2.1
    · exact block3224.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([20793664792395987941, 1943698265928807816, 191138506223166728, 10455089436914527, 231583220057123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3220.2.2
    · exact block3221.2.2
    · exact block3222.2.2
    · exact block3223.2.2
    · exact block3224.2.2


theorem block3218 : Check 13 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
    70907086130573594521 71902605170235707395 72918106440226877317 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([40320986709620747345, 3224281466094899966, 193276548722981423, 4786050364811397, 3556948008037] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3219.1
    · exact block3225.1
    · exact block3226.1
    · exact block3227.1
    · exact block3228.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([40789703352909755579, 3279903628181571277, 196596102152515092, 4853422778310640, 3550706692432] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3219.2.1
    · exact block3225.2.1
    · exact block3226.2.1
    · exact block3227.2.1
    · exact block3228.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([41268843262684630773, 3336542397271033064, 199973791098883024, 4921759418110492, 3544476328357] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3219.2.2
    · exact block3225.2.2
    · exact block3226.2.2
    · exact block3227.2.2
    · exact block3228.2.2


theorem block3181 : Check 14 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    3185180552802812196056 3200537522487779625352 3217143258676302663521 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([2299015402938259011526, 70907086130573594521, 4144664316612422013, 139437036979384554, 1719565629673519, 474615174866030] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3182.1
    · exact block3218.1
    · exact block3229.1
    · exact block3230.1
    · exact block3231.1
    · exact block3232.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([2301594989067547262826, 71902605170235707395, 4211392125175003342, 141361701299167523, 1712224473067056, 465082784262143] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3182.2.1
    · exact block3218.2.1
    · exact block3229.2.1
    · exact block3230.2.1
    · exact block3231.2.1
    · exact block3232.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([2305176351943644807511, 72918106440226877317, 4279243200036721901, 143314042222108538, 1705090150754721, 455741846598315] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3182.2.2
    · exact block3218.2.2
    · exact block3229.2.2
    · exact block3230.2.2
    · exact block3231.2.2
    · exact block3232.2.2


theorem block3235 : Check 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
    38000996615711819736 38482827738273383206 38973879917721999589 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([18683123137244856080, 1882910138886613185, 166665475708631120, 7897176177640537, 119457042650882] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3236.1
    · exact block3237.1
    · exact block3238.1
    · exact block3239.1
    · exact block3240.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([18845631476699518070, 1913411793371047286, 169617506694340788, 8035965209284739, 120679202762268] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3236.2.1
    · exact block3237.2.1
    · exact block3238.2.1
    · exact block3239.2.1
    · exact block3240.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([19011716882409387621, 1944447770184012016, 172623319121282850, 8177206033182130, 121913866743705] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3236.2.2
    · exact block3237.2.2
    · exact block3238.2.2
    · exact block3239.2.2
    · exact block3240.2.2


theorem block3234 : Check 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
    66027501018462986800 66956815912039961886 67902847054464206845 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([38000996615711819736, 3015311857553377041, 158647692146979416, 2992310558218608, 44437058353081] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3235.1
    · exact block3241.1
    · exact block3242.1
    · exact block3243.1
    · exact block3244.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([38482827738273383206, 3063722302255386964, 161110014929066615, 3026962646936317, 44162045245129] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3235.2.1
    · exact block3241.2.1
    · exact block3242.2.1
    · exact block3243.2.1
    · exact block3244.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([38973879917721999589, 3112951340250279746, 163611225458142485, 3062024499944805, 43888734144743] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3235.2.2
    · exact block3241.2.2
    · exact block3242.2.2
    · exact block3243.2.2
    · exact block3244.2.2


theorem block3233 : Check 14 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
    97643631778988171120 99028615177209153486 100437311465516371877 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([66027501018462986800, 3631220097316114826, 103632811932524204, 2122945369801539, 703015236377223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3234.1
    · exact block3245.1
    · exact block3246.1
    · exact block3247.1
    · exact block3248.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([66956815912039961886, 3684724248190060502, 104835788937166126, 2092889029981581, 685868512331873] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3234.2.1
    · exact block3245.2.1
    · exact block3246.2.1
    · exact block3247.2.1
    · exact block3248.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 20 1 start)))
      (fun i => ([67902847054464206845, 3739052206565680611, 106054692488664726, 2063371836793707, 669140001335506] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3234.2.2
    · exact block3245.2.2
    · exact block3246.2.2
    · exact block3247.2.2
    · exact block3248.2.2


theorem block3180 : Check 15 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
    4312558550664787938576 4343454055385301914364 4375864305861139382795 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([3185180552802812196056, 97643631778988171120, 3582072539174269335, 83473073001992217, 11508988768255073, 1881673859483585] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3181.1
    · exact block3233.1
    · exact block3249.1
    · exact block3250.1
    · exact block3251.1
    · exact block3252.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([3200537522487779625352, 99028615177209153486, 3625915693528601711, 83003705859200854, 11195340936857423, 1807176268813236] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3181.2.1
    · exact block3233.2.1
    · exact block3249.2.1
    · exact block3250.2.1
    · exact block3251.2.1
    · exact block3252.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 16 1 (many cos48 48 20 1 start))
      (fun i => ([3217143258676302663521, 100437311465516371877, 3670410886660743379, 82558352296827091, 10891109744996685, 1735628121792602] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3181.2.2
    · exact block3233.2.2
    · exact block3249.2.2
    · exact block3250.2.2
    · exact block3251.2.2
    · exact block3252.2.2


theorem block3256 : Check 12 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
    34951810533815360467 35395041433391450998 35845820368563024590 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([17124537003073648051, 1776774644607405899, 142768738166547735, 5808717696873782, 46730724084910] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3257.1
    · exact block3258.1
    · exact block3259.1
    · exact block3260.1
    · exact block3261.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([17294854602386386382, 1803613867965932928, 145075769685225859, 5897029621384622, 47029184242042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3257.2.1
    · exact block3258.2.1
    · exact block3259.2.1
    · exact block3260.2.1
    · exact block3261.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([17468282096821648982, 1830888007084596731, 147420944857682422, 5986695802203559, 47329550606859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3257.2.2
    · exact block3258.2.2
    · exact block3259.2.2
    · exact block3260.2.2
    · exact block3261.2.2


theorem block3255 : Check 13 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
    59266605595655120739 60063122248035178054 60872559954974705822 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([34951810533815360467, 2664344740914821874, 122608272757827884, 1732742860747918, 124426049336418] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3256.1
    · exact block3262.1
    · exact block3263.1
    · exact block3264.1
    · exact block3265.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([35395041433391450998, 2703407425200840610, 124289263258479658, 1747151630289559, 123140166514031] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3256.2.1
    · exact block3262.2.1
    · exact block3263.2.1
    · exact block3264.2.1
    · exact block3265.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([35845820368563024590, 2743070808775658156, 125993700067168894, 1761701044740612, 121867572666434] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3256.2.2
    · exact block3262.2.2
    · exact block3263.2.2
    · exact block3264.2.2
    · exact block3265.2.2


theorem block3254 : Check 14 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
    85257313686475522731 86384574000844382062 87529435914962513046 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([59266605595655120739, 3010930110350370892, 74352874303381569, 3243267174890670, 938354696235985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3255.1
    · exact block3266.1
    · exact block3267.1
    · exact block3268.1
    · exact block3269.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([60063122248035178054, 3050685438059500424, 74980844018512163, 3182392793951870, 911963905153054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3255.2.1
    · exact block3266.2.1
    · exact block3267.2.1
    · exact block3268.2.1
    · exact block3269.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([60872559954974705822, 3090992352065736588, 75617826211464083, 3122758403165654, 886315342842225] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3255.2.2
    · exact block3266.2.2
    · exact block3267.2.2
    · exact block3268.2.2
    · exact block3269.2.2


theorem block3253 : Check 15 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
    110884591247043628163 112192753060957718454 113523530729677190014 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([85257313686475522731, 2878066707188108382, 86557758957913259, 15346869026805940, 2141117450970630] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3254.1
    · exact block3270.1
    · exact block3271.1
    · exact block3272.1
    · exact block3273.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([86384574000844382062, 2906342337121809754, 85324861843440251, 14900957666351729, 2050814598314813] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3254.2.1
    · exact block3270.2.1
    · exact block3271.2.1
    · exact block3272.2.1
    · exact block3273.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 2 (many cos48 48 20 1 start))
      (fun i => ([87529435914962513046, 2935066623338286845, 84129728664794372, 14469350466616439, 1964320320099452] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3254.2.2
    · exact block3270.2.2
    · exact block3271.2.2
    · exact block3272.2.2
    · exact block3273.2.2


theorem block2946 : Check 16 6 (many cos48 48 20 1 start)
    586176660355325521271725 630248044118817770155805 683385900105691907870710 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 6 (many cos48 48 20 1 start)
      (fun i => ([527199547782001851643641, 4312558550664787938576, 110884591247043628163, 3179293037943565159, 241287778381191774, 34164975972515043, 2794722725270874] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2947.1
    · exact block3180.1
    · exact block3253.1
    · exact block3274.1
    · exact block3275.1
    · exact block3276.1
    · exact block3277.1
  · refine merge cos48 48 (charge 2240 4 2) 15 6 (many cos48 48 20 1 start)
      (fun i => ([570824540389169753040549, 4343454055385301914364, 112192753060957718454, 3173341076730571225, 234429071388676426, 32927404892220152, 2660472147672316] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2947.2.1
    · exact block3180.2.1
    · exact block3253.2.1
    · exact block3274.2.1
    · exact block3275.2.1
    · exact block3276.2.1
    · exact block3277.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 6 (many cos48 48 20 1 start)
      (fun i => ([623496247334642645138410, 4375864305861139382795, 113523530729677190014, 3168386621421083453, 227798264330257910, 31738141409776187, 2532670588225924] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2947.2.2
    · exact block3180.2.2
    · exact block3253.2.2
    · exact block3274.2.2
    · exact block3275.2.2
    · exact block3276.2.2
    · exact block3277.2.2


theorem block3285 : Check 9 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    639090681938231508812 641588155357898497984 644559123693671209954 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([415418607675515347116, 17905243865278307688, 1053752125002259876, 30537260596286173, 285989645486036, 115330953153533] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3286.1
    · exact block3287.1
    · exact block3288.1
    · exact block3289.1
    · exact block3290.1
    · exact block3291.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([421187892298669618224, 17639939449984548712, 1038938408701949906, 30208581454657738, 286475090795915, 116490239659505] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3286.2.1
    · exact block3287.2.1
    · exact block3288.2.1
    · exact block3289.2.1
    · exact block3290.2.1
    · exact block3291.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([427379447538517755982, 17378882582412801538, 1024336050596822584, 29883570744484835, 286968623277841, 117661179110036] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3286.2.2
    · exact block3287.2.2
    · exact block3288.2.2
    · exact block3289.2.2
    · exact block3290.2.2
    · exact block3291.2.2


theorem block3284 : Check 10 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    894046551621498804640 893263362330357984726 892999358279125562816 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([639090681938231508812, 22704397301842188974, 659532820711133913, 15293327511769199, 3610286546093779, 571709742844104] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3285.1
    · exact block3292.1
    · exact block3293.1
    · exact block3294.1
    · exact block3295.1
    · exact block3296.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([641588155357898497984, 22401082295291332951, 652989446864019278, 15410108595769137, 3666134892230079, 584583310795276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3285.2.1
    · exact block3292.2.1
    · exact block3293.2.1
    · exact block3294.2.1
    · exact block3295.2.1
    · exact block3296.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([644559123693671209954, 22102007701354669823, 646522307294713475, 15528798097128547, 3722919199790270, 597746761425321] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3285.2.2
    · exact block3292.2.2
    · exact block3293.2.2
    · exact block3294.2.2
    · exact block3295.2.2
    · exact block3296.2.2


theorem block3283 : Check 11 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    1142090342072018936320 1139326315175245552390 1137118123393741500668 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([894046551621498804640, 21793905579949628348, 577550766534663543, 77167191476545383, 10064265477126280, 755857291986670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3284.1
    · exact block3297.1
    · exact block3298.1
    · exact block3299.1
    · exact block3300.1
    · exact block3301.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([893263362330357984726, 21569876981221134688, 580943393304381742, 78488512026952365, 10281895164089979, 775460163048862] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3284.2.1
    · exact block3297.2.1
    · exact block3298.2.1
    · exact block3299.2.1
    · exact block3300.2.1
    · exact block3301.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([892999358279125562816, 21348895336992223178, 584430790992403511, 79834655037830722, 10504367703795678, 795571427107926] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3284.2.2
    · exact block3297.2.2
    · exact block3298.2.2
    · exact block3299.2.2
    · exact block3300.2.2
    · exact block3301.2.2


theorem block3282 : Check 12 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    1452989758720445941036 1451301904202040633922 1450231676473994923184 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1142090342072018936320, 23559648492800559802, 1519904253806162935, 170082086744511555, 11115246750728890, 342965267364178] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3283.1
    · exact block3302.1
    · exact block3303.1
    · exact block3304.1
    · exact block3305.1
    · exact block3306.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1139326315175245552390, 23540387005339700838, 1544678415839316122, 173320820855346367, 11346885680643808, 348931779569196] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3283.2.1
    · exact block3302.2.1
    · exact block3303.2.1
    · exact block3304.2.1
    · exact block3305.2.1
    · exact block3306.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1137118123393741500668, 23524883222401593274, 1569918724087927924, 176624272503571213, 11583375319338238, 355002090238023] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3283.2.2
    · exact block3302.2.2
    · exact block3303.2.2
    · exact block3304.2.2
    · exact block3305.2.2
    · exact block3306.2.2


theorem block3307 : Check 12 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    38292578452839890878 38677875979171871666 39072288100770797861 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([20301634280391549022, 1694746886543899086, 171593774929489772, 9720042089741007, 229820932355151] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3308.1
    · exact block3309.1
    · exact block3310.1
    · exact block3311.1
    · exact block3312.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([20381188513005940938, 1722674440692665428, 174769736895151359, 9909026126361673, 233088693587572] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3308.2.1
    · exact block3309.2.1
    · exact block3310.2.1
    · exact block3311.2.1
    · exact block3312.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([20464206027581415189, 1751110329231646617, 178006776956300149, 10101698302918044, 236402918226797] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3308.2.2
    · exact block3309.2.2
    · exact block3310.2.2
    · exact block3311.2.2
    · exact block3312.2.2


theorem block3281 : Check 13 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    1969398838802853071816 1973807897603386126254 1978965634109519360634 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1452989758720445941036, 38292578452839890878, 2960579779730790952, 183496104593775261, 4754583244754810, 1541802943070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3282.1
    · exact block3307.1
    · exact block3313.1
    · exact block3314.1
    · exact block3315.1
    · exact block3316.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1451301904202040633922, 38677875979171871666, 3010383299759865305, 186577283089587236, 4820871142265559, 1540021373121] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3282.2.1
    · exact block3307.2.1
    · exact block3313.2.1
    · exact block3314.2.1
    · exact block3315.2.1
    · exact block3316.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1450231676473994923184, 39072288100770797861, 3061076895027242187, 189711296651734396, 4888098385605528, 1538241861795] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3282.2.2
    · exact block3307.2.2
    · exact block3313.2.2
    · exact block3314.2.2
    · exact block3315.2.2
    · exact block3316.2.2


theorem block3318 : Check 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    36655258935914134227 37092086623875898922 37537440320341683083 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([18334069715239806707, 1774954212413665675, 161168817238826271, 7858545473425132, 126903280222962] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3319.1
    · exact block3320.1
    · exact block3321.1
    · exact block3322.1
    · exact block3323.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([18471956023661367706, 1803304162106735857, 163990295915967363, 7996197950377543, 128241685334142] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3319.2.1
    · exact block3320.2.1
    · exact block3321.2.1
    · exact block3322.2.1
    · exact block3323.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([18613139897702452731, 1832145252641887459, 166862672815661693, 8136273332186694, 129594206142240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3319.2.2
    · exact block3320.2.2
    · exact block3321.2.2
    · exact block3322.2.2
    · exact block3323.2.2


theorem block3317 : Check 13 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    63548983024431621923 64410529630315985322 65287646363669657459 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([36655258935914134227, 2882225515174239515, 155719951856452089, 3064514335043425, 36041490458240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3318.1
    · exact block3324.1
    · exact block3325.1
    · exact block3326.1
    · exact block3327.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([37092086623875898922, 2927982818218537377, 158116593536359721, 3100273970351887, 35840547993356] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3318.2.1
    · exact block3324.2.1
    · exact block3325.2.1
    · exact block3326.2.1
    · exact block3327.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([37537440320341683083, 2974506250238237530, 160550796182076513, 3136458794959977, 35640725844910] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3318.2.2
    · exact block3324.2.2
    · exact block3325.2.2
    · exact block3326.2.2
    · exact block3327.2.2


theorem block3280 : Check 14 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    2753513191215134220718 2768675907786142485026 2784775482481840304184 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1969398838802853071816, 63548983024431621923, 3505601539827849201, 102778245761954318, 1966031814039056, 653699024109116] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3281.1
    · exact block3317.1
    · exact block3328.1
    · exact block3329.1
    · exact block3330.1
    · exact block3331.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1973807897603386126254, 64410529630315985322, 3556730806200209214, 103972927013640187, 1940266278671187, 638317756350846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3281.2.1
    · exact block3317.2.1
    · exact block3328.2.1
    · exact block3329.2.1
    · exact block3330.2.1
    · exact block3331.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([1978965634109519360634, 65287646363669657459, 3608639719959194648, 105183177843700158, 1914952010621780, 623298403463375] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3281.2.2
    · exact block3317.2.2
    · exact block3328.2.2
    · exact block3329.2.2
    · exact block3330.2.2
    · exact block3331.2.2


theorem block3334 : Check 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    34408498125839480431 34836274572266133154 35271382533053970910 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([16927449975331983087, 1736959353039771603, 141540938282295135, 5861904233886510, 50616995617060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3335.1
    · exact block3336.1
    · exact block3337.1
    · exact block3338.1
    · exact block3339.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([17088477029345970970, 1763098553849245966, 143822977566313491, 5951324832015101, 50953494386715] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3335.2.1
    · exact block3336.2.1
    · exact block3337.2.1
    · exact block3338.2.1
    · exact block3339.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([17252507884948084766, 1789660186836572840, 146142692200344948, 6042120778816955, 51292230180132] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3335.2.2
    · exact block3336.2.2
    · exact block3337.2.2
    · exact block3338.2.2
    · exact block3339.2.2


theorem block3333 : Check 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    58409586290537634479 59185342156489275394 59973712580832314750 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([34408498125839480431, 2624676269396813238, 122704936681664274, 1778763234721023, 114944103289552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3334.1
    · exact block3340.1
    · exact block3341.1
    · exact block3342.1
    · exact block3343.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([34836274572266133154, 2663067947692347100, 124387317574896010, 1793985832164442, 113802141099941] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3334.2.1
    · exact block3340.2.1
    · exact block3341.2.1
    · exact block3342.2.1
    · exact block3343.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([35271382533053970910, 2702048980598954756, 126093168263344010, 1809356883711346, 112671524230405] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3334.2.2
    · exact block3340.2.2
    · exact block3341.2.2
    · exact block3342.2.2
    · exact block3343.2.2


theorem block3332 : Check 14 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    84181248828133257151 85284997526073639666 86405982751778277046 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([58409586290537634479, 2983289581577407045, 74680650132719613, 3079253587361561, 904635437220353] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3333.1
    · exact block3344.1
    · exact block3345.1
    · exact block3346.1
    · exact block3347.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([59185342156489275394, 3022630225051735469, 75325617917561689, 3022636678541806, 879647839728887] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3333.2.1
    · exact block3344.2.1
    · exact block3345.2.1
    · exact block3346.2.1
    · exact block3347.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([59973712580832314750, 3062515753908519401, 75979570133768574, 2967151543127276, 855350442955530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3333.2.2
    · exact block3344.2.2
    · exact block3345.2.2
    · exact block3346.2.2
    · exact block3347.2.2


theorem block3279 : Check 15 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    3717571737478856676188 3744776438567792390766 3773111979227426849212 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([2753513191215134220718, 84181248828133257151, 2856570522903218523, 84184783078927558, 14772519920344396, 2082900822480835] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3280.1
    · exact block3332.1
    · exact block3348.1
    · exact block3349.1
    · exact block3350.1
    · exact block3351.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([2768675907786142485026, 85284997526073639666, 2884885305880126413, 83041764087542018, 14349034882852637, 1996230252402505] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3280.2.1
    · exact block3332.2.1
    · exact block3348.2.1
    · exact block3349.2.1
    · exact block3350.2.1
    · exact block3351.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([2784775482481840304184, 86405982751778277046, 2913640485908871003, 81933901479490778, 13938954477965897, 1913166089137514] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3280.2.2
    · exact block3332.2.2
    · exact block3348.2.2
    · exact block3349.2.2
    · exact block3350.2.2
    · exact block3351.2.2


theorem block3355 : Check 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    31251498130562219084 31629315157915552212 32012919646025114182 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([15536723294498684052, 1596584921513469885, 117193757080284060, 4040621665699561, 9087545410785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3356.1
    · exact block3357.1
    · exact block3358.1
    · exact block3359.1
    · exact block3360.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([15694783338672763148, 1618746751609728833, 118893537861813260, 4092721505170165, 9113094749680] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3356.2.1
    · exact block3357.2.1
    · exact block3358.2.1
    · exact block3359.2.1
    · exact block3360.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([15855381326648515542, 1641236633097310189, 120618457272538667, 4145501893827304, 9138715919712] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3356.2.2
    · exact block3357.2.2
    · exact block3358.2.2
    · exact block3359.2.2
    · exact block3360.2.2


theorem block3354 : Check 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    51471469665195222876 52113051400410621580 52764023943083603142 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([31251498130562219084, 2251237132977045078, 90504540579515056, 1072745735219004, 227352086329606] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3355.1
    · exact block3361.1
    · exact block3362.1
    · exact block3363.1
    · exact block3364.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([31629315157915552212, 2280975596967094836, 91580365876016187, 1075493005409645, 224181847550847] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3355.2.1
    · exact block3361.2.1
    · exact block3362.2.1
    · exact block3363.2.1
    · exact block3364.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([32012919646025114182, 2311124965275748791, 92669257216794953, 1078297143965702, 221055815157331] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3355.2.2
    · exact block3361.2.2
    · exact block3362.2.2
    · exact block3363.2.2
    · exact block3364.2.2


theorem block3353 : Check 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    72135914765308740892 73001075710719897572 73878647631257334182 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([51471469665195222876, 2397270676975477053, 54723163447718179, 4829024830681414, 1149685436416253] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3354.1
    · exact block3365.1
    · exact block3366.1
    · exact block3367.1
    · exact block3368.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([52113051400410621580, 2425080243720938742, 54926788055560621, 4728633117681531, 1113949215156385] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3354.2.1
    · exact block3365.2.1
    · exact block3366.2.1
    · exact block3367.2.1
    · exact block3368.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([52764023943083603142, 2453236426445452003, 55136931289944749, 4630523276646640, 1079323799921785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3354.2.2
    · exact block3365.2.2
    · exact block3366.2.2
    · exact block3367.2.2
    · exact block3368.2.2


theorem block3352 : Check 15 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
    93444988613302956060 94363996923226643220 95300168275188331950 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([72135914765308740892, 2283382396159827448, 99974528192533460, 18926608798173190, 2310907534578154] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3353.1
    · exact block3369.1
    · exact block3370.1
    · exact block3371.1
    · exact block3372.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([73001075710719897572, 2298623804536700841, 97972880565421525, 18350807455240008, 2209737754708879] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3353.2.1
    · exact block3369.2.1
    · exact block3370.2.1
    · exact block3371.2.1
    · exact block3372.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 20 1 start)))
      (fun i => ([73878647631257334182, 2314203250388363358, 96027917938187783, 17794270516561360, 2112997111101287] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3353.2.2
    · exact block3369.2.2
    · exact block3370.2.2
    · exact block3371.2.2
    · exact block3372.2.2


theorem block3278 : Check 16 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
    4796111915999787531484 4830718602781161967174 4866704258185753864632 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([3717571737478856676188, 93444988613302956060, 2939556784846748299, 292617407327366893, 37636604400154992, 2740626744675373] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3279.1
    · exact block3352.1
    · exact block3373.1
    · exact block3374.1
    · exact block3375.1
    · exact block3376.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([3744776438567792390766, 94363996923226643220, 2914987420586535892, 283989905129914227, 36249732253014010, 2610223968982799] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3279.2.1
    · exact block3352.2.1
    · exact block3373.2.1
    · exact block3374.2.1
    · exact block3375.2.1
    · exact block3376.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 17 1 (many cos48 48 20 1 start))
      (fun i => ([3773111979227426849212, 95300168275188331950, 2891635398234411584, 275652882297685761, 34917460791240914, 2486025936034330] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3279.2.2
    · exact block3352.2.2
    · exact block3373.2.2
    · exact block3374.2.2
    · exact block3375.2.2
    · exact block3376.2.2


theorem block3381 : Check 12 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
    27440362622603971506 27750372503494884452 28064643186169045766 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([13970380515310912114, 1395334506177326031, 92675893987739595, 2596111025736821, 565584070162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3382.1
    · exact block3383.1
    · exact block3384.1
    · exact block3385.1
    · exact block3386.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([14110211524427866996, 1412931639532579369, 93864089601379301, 2623770917561909, 565188206137] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3382.2.1
    · exact block3383.2.1
    · exact block3384.2.1
    · exact block3385.2.1
    · exact block3386.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([14252038614844750910, 1430764173335768848, 95067782414198733, 2651730312983360, 564792619185] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3382.2.2
    · exact block3383.2.2
    · exact block3384.2.2
    · exact block3385.2.2
    · exact block3386.2.2


theorem block3380 : Check 13 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
    43738724482245086970 44236958016630276244 44741744196725210454 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([27440362622603971506, 1842029688717372820, 63602388693574219, 937662585335635, 353863657850708] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3381.1
    · exact block3387.1
    · exact block3388.1
    · exact block3389.1
    · exact block3390.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([27750372503494884452, 1863686932874061152, 64238248174491776, 931518763866995, 347718344459757] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3381.2.1
    · exact block3387.2.1
    · exact block3388.2.1
    · exact block3389.2.1
    · exact block3390.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([28064643186169045766, 1885610056807701803, 64880782953062267, 925465286850545, 341679752614901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3381.2.2
    · exact block3387.2.2
    · exact block3388.2.2
    · exact block3389.2.2
    · exact block3390.2.2


theorem block3379 : Check 14 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
    59856579201205368986 60491751706951064188 61135476044611457630 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([43738724482245086970, 1850733854443553155, 44573435248054223, 6890892330789372, 1357055179580970] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3380.1
    · exact block3391.1
    · exact block3392.1
    · exact block3393.1
    · exact block3394.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([44236958016630276244, 1868996232194229452, 44427510354154821, 6736967467905169, 1311289080891951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3380.2.1
    · exact block3391.2.1
    · exact block3392.2.1
    · exact block3393.2.1
    · exact block3394.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([44741744196725210454, 1887467385262972170, 44289183866460125, 6586852818818725, 1267066424076726] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3380.2.2
    · exact block3391.2.2
    · exact block3392.2.2
    · exact block3393.2.2
    · exact block3394.2.2


theorem block3378 : Check 15 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
    78338788928378684714 78914212498632167628 79503553969586893622 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([59856579201205368986, 1843028598327879405, 124048151788250573, 22557617664266509, 2436345773483653] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3379.1
    · exact block3395.1
    · exact block3396.1
    · exact block3397.1
    · exact block3398.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([60491751706951064188, 1847311284489440082, 121156894649046066, 21842960920262794, 2326893421254237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3379.2.1
    · exact block3395.2.1
    · exact block3396.2.1
    · exact block3397.2.1
    · exact block3398.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([61135476044611457630, 1851908960797583035, 118347986462941106, 21153026011725311, 2222358194310951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3379.2.2
    · exact block3395.2.2
    · exact block3396.2.2
    · exact block3397.2.2
    · exact block3398.2.2


theorem block3377 : Check 16 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
    111453838252988189650 111384494138012770244 111352070604590782726 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([78338788928378684714, 2922962828019787664, 349795112474438013, 40450918256153989, 2614663554235229] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3378.1
    · exact block3399.1
    · exact block3400.1
    · exact block3401.1
    · exact block3402.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([78914212498632167628, 2880132863818859215, 339293863457033372, 38946148652353265, 2493078061601468] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3378.2.1
    · exact block3399.2.1
    · exact block3400.2.1
    · exact block3401.2.1
    · exact block3402.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 2 (many cos48 48 20 1 start))
      (fun i => ([79503553969586893622, 2838859874662897160, 329149258594284074, 37500659000675408, 2377146463517562] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3378.2.2
    · exact block3399.2.2
    · exact block3400.2.2
    · exact block3401.2.2
    · exact block3402.2.2


theorem block2945 : Check 17 6 (many cos48 48 20 1 start)
    651559439467140585796933 696011683617583317780421 749550202709167542279934 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 6 (many cos48 48 20 1 start)
      (fun i => ([586176660355325521271725, 4796111915999787531484, 111453838252988189650, 6105625460449784186, 650893525730737419, 46865105138575405, 1456321943341255] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2946.1
    · exact block3278.1
    · exact block3377.1
    · exact block3403.1
    · exact block3404.1
    · exact block3405.1
    · exact block3406.1
  · refine merge cos48 48 (charge 2240 4 2) 16 6 (many cos48 48 20 1 start)
      (fun i => ([630248044118817770155805, 4830718602781161967174, 111384494138012770244, 5950038789909363132, 629917596856039577, 45157484843740627, 1405474842062561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2946.2.1
    · exact block3278.2.1
    · exact block3377.2.1
    · exact block3403.2.1
    · exact block3404.2.1
    · exact block3405.2.1
    · exact block3406.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 6 (many cos48 48 20 1 start)
      (fun i => ([683385900105691907870710, 4866704258185753864632, 111352070604590782726, 5799759370252769296, 609684507401370844, 43513948744312005, 1356403054079300] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2946.2.2
    · exact block3278.2.2
    · exact block3377.2.2
    · exact block3403.2.2
    · exact block3404.2.2
    · exact block3405.2.2
    · exact block3406.2.2


theorem block3415 : Check 9 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    556519411999920030346 558668877467160468712 561183744510365873037 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([365186133983113797334, 15447967634791599770, 873897441194895072, 23398231796548612, 271741772017685, 128316737785271] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3416.1
    · exact block3417.1
    · exact block3418.1
    · exact block3419.1
    · exact block3420.1
    · exact block3421.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([369924786157213674876, 15235810052514394154, 862651243593961839, 23174409197594094, 272982773234965, 129677605564188] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3416.2.1
    · exact block3417.2.1
    · exact block3418.2.1
    · exact block3419.2.1
    · exact block3420.2.1
    · exact block3421.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([374991304934526759581, 15026799683436824924, 851552095986269751, 22952831004261435, 274234108559375, 131052906075293] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3416.2.2
    · exact block3417.2.2
    · exact block3418.2.2
    · exact block3419.2.2
    · exact block3420.2.2
    · exact block3421.2.2


theorem block3414 : Check 10 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    769344941874257312874 768994316279185669044 769041434094374374699 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([556519411999920030346, 19027929957085098512, 525582121697816566, 15151923595598865, 3669289401115614, 539012369889889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3415.1
    · exact block3422.1
    · exact block3423.1
    · exact block3424.1
    · exact block3425.1
    · exact block3426.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([558668877467160468712, 18794432634414120318, 521055837317814410, 15290480155478995, 3725189564921910, 550793673104636] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3415.2.1
    · exact block3422.2.1
    · exact block3423.2.1
    · exact block3424.2.1
    · exact block3425.2.1
    · exact block3426.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([561183744510365873037, 18563945321496834879, 516579591806532157, 15431018948953622, 3782006767716340, 562832482664676] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3415.2.2
    · exact block3422.2.2
    · exact block3423.2.2
    · exact block3424.2.2
    · exact block3425.2.2
    · exact block3426.2.2


theorem block3413 : Check 11 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    977621447772185032872 975919473350806795872 974642244767459988705 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([769344941874257312874, 18030302705897730511, 529617697127146083, 75397743780909263, 9203556808173268, 645840835561534] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3414.1
    · exact block3427.1
    · exact block3428.1
    · exact block3429.1
    · exact block3430.1
    · exact block3431.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([768994316279185669044, 17867825177531822786, 533589216038104239, 76634762875619664, 9392421866704338, 661308606025289] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3414.2.1
    · exact block3427.2.1
    · exact block3428.2.1
    · exact block3429.2.1
    · exact block3430.2.1
    · exact block3431.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([769041434094374374699, 17707493801700842987, 537646684003355613, 77893948106338864, 9585259362237572, 677146826776398] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3414.2.2
    · exact block3427.2.2
    · exact block3428.2.2
    · exact block3429.2.2
    · exact block3430.2.2
    · exact block3431.2.2


theorem block3412 : Check 12 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    1252452846024392781748 1252034662348309083112 1252091477515877137281 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([977621447772185032872, 20440172772069288510, 1436827042016561688, 152682196911579549, 9180752054876303, 236029172997753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3413.1
    · exact block3432.1
    · exact block3433.1
    · exact block3434.1
    · exact block3435.1
    · exact block3436.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([975919473350806795872, 20455990098508557844, 1459197711455742664, 155392196136643639, 9354276068089669, 239430556510550] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3413.2.1
    · exact block3432.2.1
    · exact block3433.2.1
    · exact block3434.2.1
    · exact block3435.2.1
    · exact block3436.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([974642244767459988705, 20474830752981576892, 1481961806080104103, 158152416335718204, 9531093473992173, 242880956887043] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3413.2.2
    · exact block3432.2.2
    · exact block3433.2.2
    · exact block3434.2.2
    · exact block3435.2.2
    · exact block3436.2.2


theorem block3437 : Check 12 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    34486100013760876452 34840452494288308892 35202163156117372573 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([17984726341247711692, 1579781803776774959, 150523717631450972, 7759205226659159, 140965743190542] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3438.1
    · exact block3439.1
    · exact block3440.1
    · exact block3441.1
    · exact block3442.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([18076949541552378196, 1604281747709692205, 153098237524081552, 7894085645789551, 142533113448136] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3438.2.1
    · exact block3439.2.1
    · exact block3440.2.1
    · exact block3441.2.1
    · exact block3442.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([18172038681183451341, 1629197134174638404, 155718301585947562, 8031321153071733, 144117910986066] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3438.2.2
    · exact block3439.2.2
    · exact block3440.2.2
    · exact block3441.2.2
    · exact block3442.2.2


theorem block3411 : Check 13 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    1714927129364997613948 1719872673350903607120 1725396497928095056043 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([1252452846024392781748, 34486100013760876452, 2634401915748305608, 149758927924011111, 3197061187876973, 22732628524895] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3412.1
    · exact block3437.1
    · exact block3443.1
    · exact block3444.1
    · exact block3445.1
    · exact block3446.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([1252034662348309083112, 34840452494288308892, 2675299100017572016, 152025186972928387, 3234785998620546, 22631915144994] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3412.2.1
    · exact block3437.2.1
    · exact block3443.2.1
    · exact block3444.2.1
    · exact block3445.2.1
    · exact block3446.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([1252091477515877137281, 35202163156117372573, 2716867919551361075, 154326424767465297, 3272963435722546, 22531647960081] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3412.2.2
    · exact block3437.2.2
    · exact block3443.2.2
    · exact block3444.2.2
    · exact block3445.2.2
    · exact block3446.2.2


theorem block3448 : Check 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    32954697080946184682 33337577206065154735 33727187924150420742 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([16480334378931429362, 1622086434879216719, 137690172061141776, 6003355782463242, 62481779674700] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3449.1
    · exact block3450.1
    · exact block3451.1
    · exact block3452.1
    · exact block3453.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([16614361917521863791, 1646210559919772424, 139894158446148106, 6095747229113433, 62943446620447] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3449.2.1
    · exact block3450.2.1
    · exact block3451.2.1
    · exact block3452.2.1
    · exact block3453.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([16751111630425676166, 1670721360311025164, 142134358636103618, 6189570861692994, 63408524742539] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3449.2.2
    · exact block3450.2.2
    · exact block3451.2.2
    · exact block3452.2.2
    · exact block3453.2.2


theorem block3447 : Check 13 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    56018412564641808210 56733444474620948711 57460222318635740862 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([32954697080946184682, 2506975267769140068, 122708876666135655, 1920716309094779, 89836229013396] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3448.1
    · exact block3454.1
    · exact block3455.1
    · exact block3456.1
    · exact block3457.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([33337577206065154735, 2543380993589219964, 124390373779295903, 1938300043203924, 89046734775439] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3448.2.1
    · exact block3454.2.1
    · exact block3455.2.1
    · exact block3456.2.1
    · exact block3457.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([33727187924150420742, 2580342556145459380, 126095329063336733, 1956056904433304, 88264178731110] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3448.2.2
    · exact block3454.2.2
    · exact block3455.2.2
    · exact block3456.2.2
    · exact block3457.2.2


theorem block3410 : Check 14 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    2397347269609602444200 2411016534778661654214 2425403321311793104463 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([1714927129364997613948, 56018412564641808210, 2898674693110755895, 75642567474433842, 2645855474732364, 811032431975496] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3411.1
    · exact block3447.1
    · exact block3458.1
    · exact block3459.1
    · exact block3460.1
    · exact block3461.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([1719872673350903607120, 56733444474620948711, 2936738619019573022, 76332162474361709, 2600314476955805, 789805145632437] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3411.2.1
    · exact block3447.2.1
    · exact block3458.2.1
    · exact block3459.2.1
    · exact block3460.2.1
    · exact block3461.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([1725396497928095056043, 57460222318635740862, 2975327008771004499, 77030710142302946, 2555634561122742, 769133444575150] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3411.2.2
    · exact block3447.2.2
    · exact block3458.2.2
    · exact block3459.2.2
    · exact block3460.2.2
    · exact block3461.2.2


theorem block3464 : Check 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    30616302107479458087 30977177355484638297 31343658425368041955 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([15261803649971303751, 1550506644319430598, 117287470023125026, 4228809437702651, 14007524451506] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3465.1
    · exact block3466.1
    · exact block3467.1
    · exact block3468.1
    · exact block3469.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([15407852520232548817, 1572015559870645532, 118994880645432345, 4284322432585041, 14056434614227] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3465.2.1
    · exact block3466.2.1
    · exact block3467.2.1
    · exact block3468.2.1
    · exact block3469.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([15556324204461702539, 1593843267960981963, 120727668958438114, 4340572936470592, 14105515556877] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3465.2.2
    · exact block3466.2.2
    · exact block3467.2.2
    · exact block3468.2.2
    · exact block3469.2.2


theorem block3463 : Check 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    50664624335480813231 51287907027898790025 51920392980646871859 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([30616302107479458087, 2222965730521422159, 92728119361332618, 1123465428875232, 198164089624226] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3464.1
    · exact block3470.1
    · exact block3471.1
    · exact block3472.1
    · exact block3473.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([30977177355484638297, 2252412446375469404, 93841947453012060, 1127938519409645, 195583119812401] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3464.2.1
    · exact block3470.2.1
    · exact block3471.2.1
    · exact block3472.2.1
    · exact block3473.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([31343658425368041955, 2282267583256074888, 94969427245412802, 1132470721583818, 193035765602586] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3464.2.2
    · exact block3470.2.2
    · exact block3471.2.2
    · exact block3472.2.2
    · exact block3473.2.2


theorem block3462 : Check 14 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    71337711528759555735 72188177540930782281 73050871459699068723 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([50664624335480813231, 2397971041519037479, 55576395247641806, 4323588440920366, 1070659067099226] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3463.1
    · exact block3474.1
    · exact block3475.1
    · exact block3476.1
    · exact block3477.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([51287907027898790025, 2425998320916852150, 55837344921071842, 4236601775767865, 1038525672929948] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3463.2.1
    · exact block3474.2.1
    · exact block3475.2.1
    · exact block3476.2.1
    · exact block3477.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([51920392980646871859, 2454375491242731894, 56104505522154112, 4151522173370718, 1007356689423753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3463.2.2
    · exact block3474.2.2
    · exact block3475.2.2
    · exact block3476.2.2
    · exact block3477.2.2


theorem block3409 : Check 15 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    3210813292601167367182 3233457843425471054472 3256960555955798911341 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([2397347269609602444200, 71337711528759555735, 2279636737474307630, 92872189628025252, 17544327328358297, 2191151515199266] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3410.1
    · exact block3462.1
    · exact block3478.1
    · exact block3479.1
    · exact block3480.1
    · exact block3481.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([2411016534778661654214, 72188177540930782281, 2296009765222693605, 91125374598995688, 17024832936457308, 2097688304924799] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3410.2.1
    · exact block3462.2.1
    · exact block3478.2.1
    · exact block3479.2.1
    · exact block3480.2.1
    · exact block3481.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([2425403321311793104463, 73050871459699068723, 2312707162511499734, 89427361970561101, 16522272660325648, 2008211752630949] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3410.2.2
    · exact block3462.2.2
    · exact block3478.2.2
    · exact block3479.2.2
    · exact block3480.2.2
    · exact block3481.2.2


theorem block3485 : Check 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    27344313995620757596 27651672463566959308 27963290402521453982 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([13900738458438438388, 1388326058000033517, 93763979473012106, 2707189177328872, 94509702289] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3486.1
    · exact block3487.1
    · exact block3488.1
    · exact block3489.1
    · exact block3490.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([14037513382293142692, 1405900595140111918, 94974359199583525, 2736505863756396, 94482669500] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3486.2.1
    · exact block3487.2.1
    · exact block3488.2.1
    · exact block3489.2.1
    · exact block3490.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([14176266351262340334, 1423711314312090896, 96200640890218628, 2766145128338385, 94455644443] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3486.2.2
    · exact block3487.2.2
    · exact block3488.2.2
    · exact block3489.2.2
    · exact block3490.2.2


theorem block3484 : Check 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    43744522504879645180 44242527258598303124 44747125489105314590 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([27344313995620757596, 1849868945207431665, 65279639092400831, 912972746617339, 333155093128717] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3485.1
    · exact block3491.1
    · exact block3492.1
    · exact block3493.1
    · exact block3494.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([27651672463566959308, 1871745960777717939, 65941296139188706, 907980146901749, 327539798013462] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3485.2.1
    · exact block3491.2.1
    · exact block3492.2.1
    · exact block3493.2.1
    · exact block3494.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([27963290402521453982, 1893893222664413625, 66609953554984903, 903066049341233, 322019148124655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3485.2.2
    · exact block3491.2.2
    · exact block3492.2.2
    · exact block3493.2.2
    · exact block3494.2.2


theorem block3483 : Check 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    60011013643858066300 60650719294588339604 61299030893068386590 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([43744522504879645180, 1871145472934062659, 44479079269895049, 6526193955947131, 1311952902383155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3484.1
    · exact block3495.1
    · exact block3496.1
    · exact block3497.1
    · exact block3498.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([44242527258598303124, 1889836362143800596, 44373372884590338, 6382662514624703, 1268436821342069] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3484.2.1
    · exact block3495.2.1
    · exact block3496.2.1
    · exact block3497.2.1
    · exact block3498.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([44747125489105314590, 1908740728880969824, 44274738663936758, 6242625594460457, 1226364122381037] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3484.2.2
    · exact block3495.2.2
    · exact block3496.2.2
    · exact block3497.2.2
    · exact block3498.2.2


theorem block3482 : Check 15 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    78377263187381658796 78970508875985075740 79577434104954268182 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([60011013643858066300, 1847963236376192685, 118693847676515991, 21745885027233306, 2376436712887590] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3483.1
    · exact block3499.1
    · exact block3500.1
    · exact block3501.1
    · exact block3502.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([60650719294588339604, 1853220207797406752, 115982421365619735, 21066073158878005, 2270966572407020] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3483.2.1
    · exact block3499.2.1
    · exact block3500.2.1
    · exact block3501.2.1
    · exact block3502.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([61299030893068386590, 1858779889688391408, 113347403834982049, 20409486388637138, 2170177368924546] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3483.2.2
    · exact block3499.2.2
    · exact block3500.2.2
    · exact block3501.2.2
    · exact block3502.2.2


theorem block3408 : Check 16 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    4139024590557428211094 4165096854098639259224 4192253912189886613801 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([3210813292601167367182, 78377263187381658796, 2857630279079041374, 336354393853364886, 39289732745541844, 2560149730314456] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3409.1
    · exact block3482.1
    · exact block3503.1
    · exact block3504.1
    · exact block3505.1
    · exact block3506.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([3233457843425471054472, 78970508875985075740, 2817961923691310501, 326370670223894440, 37845464880015319, 2442317417257706] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3409.2.1
    · exact block3482.2.1
    · exact block3503.2.1
    · exact block3504.2.1
    · exact block3505.2.1
    · exact block3506.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([3256960555955798911341, 79577434104954268182, 2779751782282661478, 316722369281695353, 36457466023048746, 2329908401844800] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3409.2.2
    · exact block3482.2.2
    · exact block3503.2.2
    · exact block3504.2.2
    · exact block3505.2.2
    · exact block3506.2.2


theorem block3511 : Check 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    23514059057625813046 23757209056700400498 24003366079002494461 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([12315384543906554382, 1179608477980778367, 71278408641878742, 1589775949371634, 15753255503102] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3512.1
    · exact block3513.1
    · exact block3514.1
    · exact block3515.1
    · exact block3516.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([12431592805464112290, 1193019409252067788, 72079026821318996, 1603537854337208, 15695135581209] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3512.2.1
    · exact block3513.2.1
    · exact block3514.2.1
    · exact block3515.2.1
    · exact block3516.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([12549296172274799573, 1206591425618803488, 72888784897993559, 1617420892001202, 15637230086444] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3512.2.2
    · exact block3513.2.2
    · exact block3514.2.2
    · exact block3515.2.2
    · exact block3516.2.2


theorem block3510 : Check 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    36330323705756248526 36702973608172990450 37080041101257035709 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([23514059057625813046, 1464391196615990086, 43943520914429901, 1216250606496469, 473159615519385] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3511.1
    · exact block3517.1
    · exact block3518.1
    · exact block3519.1
    · exact block3520.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([23757209056700400498, 1479602053935534656, 44295176350601386, 1201411039220016, 463670894927433] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3511.2.1
    · exact block3517.2.1
    · exact block3518.2.1
    · exact block3519.2.1
    · exact block3520.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([24003366079002494461, 1494978012290913263, 44650167591853875, 1186779448490555, 454372460690274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3511.2.2
    · exact block3517.2.2
    · exact block3518.2.2
    · exact block3519.2.2
    · exact block3520.2.2


theorem block3509 : Check 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    48927418425180021206 49372219052026300202 49822925554701919821 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([36330323705756248526, 1408075936175702172, 42683878275820099, 8875601944172446, 1503430574059666] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3510.1
    · exact block3521.1
    · exact block3522.1
    · exact block3523.1
    · exact block3524.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([36702973608172990450, 1419328762887847080, 42252372503215697, 8667394198192200, 1450111645700374] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3510.2.1
    · exact block3521.2.1
    · exact block3522.2.1
    · exact block3523.2.1
    · exact block3524.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([37080041101257035709, 1430709418498674524, 41831768578538978, 8464616279213785, 1398683664731958] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3510.2.2
    · exact block3521.2.2
    · exact block3522.2.2
    · exact block3523.2.2
    · exact block3524.2.2


theorem block3508 : Check 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    65849493033561298342 66143852865494112298 66450434736717410813 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([48927418425180021206, 1558912965986908283, 150241549831430295, 25180465341694155, 2449924599841927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3509.1
    · exact block3525.1
    · exact block3526.1
    · exact block3527.1
    · exact block3528.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([49372219052026300202, 1554683150761665840, 146542763755243124, 24365914668763653, 2339562990513344] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3509.2.1
    · exact block3525.2.1
    · exact block3526.2.1
    · exact block3527.2.1
    · exact block3528.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([49822925554701919821, 1550799228092674593, 142950473448463793, 23579913411413602, 2234172834107997] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3509.2.2
    · exact block3525.2.2
    · exact block3526.2.2
    · exact block3527.2.2
    · exact block3528.2.2


theorem block3507 : Check 16 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
    100873780245340560414 100374233234297076458 99913336314742104109 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([65849493033561298342, 3025158725964457688, 394387686202711531, 41244832051579865, 2367394346748009] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3508.1
    · exact block3529.1
    · exact block3530.1
    · exact block3531.1
    · exact block3532.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([66143852865494112298, 2967609924030561709, 382584644537567845, 39727161577025521, 2262521074501596] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3508.2.1
    · exact block3529.2.1
    · exact block3530.2.1
    · exact block3531.2.1
    · exact block3532.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 18 1 (many cos48 48 20 1 start)))
      (fun i => ([66450434736717410813, 2911928292821356936, 371179061309517492, 38268158332570865, 2162293586446895] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3508.2.2
    · exact block3529.2.2
    · exact block3530.2.2
    · exact block3531.2.2
    · exact block3532.2.2


theorem block3407 : Check 17 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
    5470437695913229364906 5482627905960476188580 5496584380248125724267 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([4139024590557428211094, 100873780245340560414, 6617712253218394523, 680590780195975808, 43578459986920749, 1039798719626381] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3408.1
    · exact block3507.1
    · exact block3533.1
    · exact block3534.1
    · exact block3535.1
    · exact block3536.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([4165096854098639259224, 100374233234297076458, 6441323933591641097, 659226392366864959, 42067019714719045, 1009037771056268] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3408.2.1
    · exact block3507.2.1
    · exact block3533.2.1
    · exact block3534.2.1
    · exact block3535.2.1
    · exact block3536.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 18 1 (many cos48 48 20 1 start))
      (fun i => ([4192253912189886613801, 99913336314742104109, 6270737319494930068, 638594236939549333, 40609239961860971, 979186840876323] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3408.2.2
    · exact block3507.2.2
    · exact block3533.2.2
    · exact block3534.2.2
    · exact block3535.2.2
    · exact block3536.2.2


theorem block3542 : Check 12 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
    19700361317026625691 19884261505493225775 20070194634748050038 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([10659955694013900691, 968744796018943537, 52547419681832222, 891137688497690, 49548529079831] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3543.1
    · exact block3544.1
    · exact block3545.1
    · exact block3546.1
    · exact block3547.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([10752980905602814671, 978555889017447433, 53056013874788323, 896923695565879, 49224781112735] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3543.2.1
    · exact block3544.2.1
    · exact block3545.2.1
    · exact block3546.2.1
    · exact block3547.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([10847080708249226958, 988471602729358833, 53569610906545668, 902749766588766, 48903148500992] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3543.2.2
    · exact block3544.2.2
    · exact block3545.2.2
    · exact block3546.2.2
    · exact block3547.2.2


theorem block3541 : Check 13 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
    29484363306314139043 29752327223034871895 30023157369433382398 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([19700361317026625691, 1125254599270709299, 29741516400662958, 1832003563144210, 596542967832078] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3542.1
    · exact block3548.1
    · exact block3549.1
    · exact block3550.1
    · exact block3551.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([19884261505493225775, 1135420260320496136, 29900130739613155, 1805326991419104, 583127093846874] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3542.2.1
    · exact block3548.2.1
    · exact block3549.2.1
    · exact block3550.2.1
    · exact block3551.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([20070194634748050038, 1145682563020425551, 30060487333016662, 1779072736857262, 570012934380980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3542.2.2
    · exact block3548.2.2
    · exact block3549.2.2
    · exact block3550.2.2
    · exact block3551.2.2


theorem block3540 : Check 14 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
    39453032480313664467 39741483819877596367 40034143277673846870 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([29484363306314139043, 1056169728059137027, 47598699454434315, 10967258762821624, 1624392638107105] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3541.1
    · exact block3552.1
    · exact block3553.1
    · exact block3554.1
    · exact block3555.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([29752327223034871895, 1062105013677568757, 46872326994583002, 10698368122105370, 1564553727800658] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3541.2.1
    · exact block3552.2.1
    · exact block3553.2.1
    · exact block3554.2.1
    · exact block3555.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([30023157369433382398, 1068125468065809742, 46162266574538537, 10436783112099727, 1506919146116899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3541.2.2
    · exact block3552.2.2
    · exact block3553.2.2
    · exact block3554.2.2
    · exact block3555.2.2


theorem block3539 : Check 15 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
    55998239862766648147 56052843730862762687 56119302187325284566 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([39453032480313664467, 1411848457766860509, 180626130264715637, 27401938617728295, 2408159887351180] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3540.1
    · exact block3556.1
    · exact block3557.1
    · exact block3558.1
    · exact block3559.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([39741483819877596367, 1400086892434279360, 176072797951037812, 26503382114829829, 2300587063216839] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3540.2.1
    · exact block3556.2.1
    · exact block3557.2.1
    · exact block3558.2.1
    · exact block3559.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([40034143277673846870, 1388748042735333428, 171651742665009136, 25636488478257789, 2197819531518860] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3540.2.2
    · exact block3556.2.2
    · exact block3557.2.2
    · exact block3558.2.2
    · exact block3559.2.2


theorem block3538 : Check 16 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
    93901298681693835667 93025102849607813863 92190428965676476614 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([55998239862766648147, 3263351539170983426, 435382773150416666, 41063418311243427, 2064410249345654] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3539.1
    · exact block3560.1
    · exact block3561.1
    · exact block3562.1
    · exact block3563.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([56052843730862762687, 3191790347672714522, 422484069107102383, 39583017144315978, 1978883135922907] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3539.2.1
    · exact block3560.2.1
    · exact block3561.2.1
    · exact block3562.2.1
    · exact block3563.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([56119302187325284566, 3122425113602835931, 410012988849824511, 38158242109059723, 1896899352675325] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3539.2.2
    · exact block3560.2.2
    · exact block3561.2.2
    · exact block3562.2.2
    · exact block3563.2.2


theorem block3537 : Check 17 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
    169314770895275421067 166339895837795694287 163473899090035772782 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([93901298681693835667, 7180642111875259884, 695998073171488499, 39190219704801534, 643408244383329] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3538.1
    · exact block3564.1
    · exact block3565.1
    · exact block3566.1
    · exact block3567.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([93025102849607813863, 6986829495814285231, 674869906477759414, 37913283399864270, 628387338232250] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3538.2.1
    · exact block3564.2.1
    · exact block3565.2.1
    · exact block3566.2.1
    · exact block3567.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 2 (many cos48 48 20 1 start))
      (fun i => ([92190428965676476614, 6799180173978238833, 654437071664101924, 36678735589712836, 613717107758036] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3538.2.2
    · exact block3564.2.2
    · exact block3565.2.2
    · exact block3566.2.2
    · exact block3567.2.2


theorem block2944 : Check 18 6 (many cos48 48 20 1 start)
    729527645330383044790913 773887847277829954037849 827363892593578177452442 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 6 (many cos48 48 20 1 start)
      (fun i => ([651559439467140585796933, 5470437695913229364906, 169314770895275421067, 12318001722828903989, 787584407414064379, 21644193360160520, 172500156725657] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2945.1
    · exact block3407.1
    · exact block3537.1
    · exact block3568.1
    · exact block3569.1
    · exact block3570.1
    · exact block3571.1
  · refine merge cos48 48 (charge 2240 4 2) 17 6 (many cos48 48 20 1 start)
      (fun i => ([696011683617583317780421, 5482627905960476188580, 166339895837795694287, 11977360327422620108, 765804414181131286, 21110160328304979, 174623110235240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2945.2.1
    · exact block3407.2.1
    · exact block3537.2.1
    · exact block3568.2.1
    · exact block3569.2.1
    · exact block3570.2.1
    · exact block3571.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 6 (many cos48 48 20 1 start)
      (fun i => ([749550202709167542279934, 5496584380248125724267, 163473899090035772782, 11647247852023808772, 744663424759753475, 20589501794868669, 176772190860819] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2945.2.2
    · exact block3407.2.2
    · exact block3537.2.2
    · exact block3568.2.2
    · exact block3569.2.2
    · exact block3570.2.2
    · exact block3571.2.2


theorem block3581 : Check 9 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    495925545413422706559 497836339218513717856 500042055575910729045 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([327986054766446729117, 13646487066039853981, 748493123365897288, 18852872118144853, 279777015042111, 133847540205906] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3582.1
    · exact block3583.1
    · exact block3584.1
    · exact block3585.1
    · exact block3586.1
    · exact block3587.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([332026709511772065246, 13470606245483525193, 739538877536480645, 18689597341421049, 281435539906469, 135297498155420] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3582.2.1
    · exact block3583.2.1
    · exact block3584.2.1
    · exact block3585.2.1
    · exact block3586.2.1
    · exact block3587.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([336333317314037973887, 13297174418368017075, 730693576146905781, 18527825878292122, 283106760316495, 136763163364494] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3582.2.2
    · exact block3583.2.2
    · exact block3584.2.2
    · exact block3585.2.2
    · exact block3586.2.2
    · exact block3587.2.2


theorem block3580 : Check 10 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    679440612035369944271 679353326503905964886 679585312067265897299 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([495925545413422706559, 16446411034645641092, 438693447842099371, 14991281424903258, 3598718544901473, 500573881952296] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3581.1
    · exact block3588.1
    · exact block3589.1
    · exact block3590.1
    · exact block3591.1
    · exact block3592.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([497836339218513717856, 16258311750654669967, 435359517359656242, 15136970112621939, 3652198022328420, 511113551977155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3581.2.1
    · exact block3588.2.1
    · exact block3589.2.1
    · exact block3590.2.1
    · exact block3591.2.1
    · exact block3592.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([500042055575910729045, 16072480936904935875, 432061402869957120, 15284608199438747, 3706529339771339, 521875136584932] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3581.2.2
    · exact block3588.2.2
    · exact block3589.2.2
    · exact block3590.2.2
    · exact block3591.2.2
    · exact block3592.2.2


theorem block3579 : Check 11 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    860265631691665017039 859197113221144221224 858468900222965839781 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([679440612035369944271, 15473008930615689876, 491800277820591725, 71747931230560318, 8318364103901907, 550487829922719] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3580.1
    · exact block3593.1
    · exact block3594.1
    · exact block3595.1
    · exact block3596.1
    · exact block3597.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([679353326503905964886, 15348323826212487665, 495861098928991231, 72871517285672196, 8479729437649757, 562648752749194] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3580.2.1
    · exact block3593.2.1
    · exact block3594.2.1
    · exact block3595.2.1
    · exact block3596.2.1
    · exact block3597.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([679585312067265897299, 15225256286827044081, 499998484971227249, 74014248573900245, 8644293703496317, 575078324646461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3580.2.2
    · exact block3593.2.2
    · exact block3594.2.2
    · exact block3595.2.2
    · exact block3596.2.2
    · exact block3597.2.2


theorem block3578 : Check 12 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    1106717068653441520771 1106933834331494165932 1107531932248852958231 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([860265631691665017039, 18162193464314278098, 1334484945378972560, 135498407671252349, 7563972606671747, 159815038777896] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3579.1
    · exact block3598.1
    · exact block3599.1
    · exact block3600.1
    · exact block3601.1
    · exact block3602.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([859197113221144221224, 18192990770919616318, 1354178505393074831, 137737548993828512, 7693682726099766, 161707744891439] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3579.2.1
    · exact block3598.2.1
    · exact block3599.2.1
    · exact block3600.2.1
    · exact block3601.2.1
    · exact block3602.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([858468900222965839781, 18226267560757393733, 1374196404320718604, 140015177247662346, 7825626674285040, 163622866520190] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3579.2.2
    · exact block3598.2.2
    · exact block3599.2.2
    · exact block3600.2.2
    · exact block3601.2.2
    · exact block3602.2.2


theorem block3603 : Check 12 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    31079826883498808344 31392303364563872120 31710663473250717351 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([16169748682066565200, 1446363866325649312, 130834874880622971, 6181606200211581, 82429705332922] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3604.1
    · exact block3605.1
    · exact block3606.1
    · exact block3607.1
    · exact block3608.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([16261190953975634200, 1467407621119198320, 132901342251037254, 6277786039306506, 83129646996817] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3604.2.1
    · exact block3605.2.1
    · exact block3606.2.1
    · exact block3607.2.1
    · exact block3608.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([16354999849015498687, 1488784026197188404, 135001456994024985, 6375471196470284, 83835532128919] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3604.2.2
    · exact block3605.2.2
    · exact block3606.2.2
    · exact block3607.2.2
    · exact block3608.2.2


theorem block3577 : Check 13 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    1520109693214856533243 1524914432197052917396 1530181297118624726805 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([1106717068653441520771, 31079826883498808344, 2316806865108105623, 121841898631176109, 2161096753635942, 57546603679376] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3578.1
    · exact block3603.1
    · exact block3609.1
    · exact block3610.1
    · exact block3611.1
    · exact block3612.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([1106933834331494165932, 31392303364563872120, 2350015306928063539, 123506673215923607, 2182369474567557, 57141486193612] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3578.2.1
    · exact block3603.2.1
    · exact block3609.2.1
    · exact block3610.2.1
    · exact block3611.2.1
    · exact block3612.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([1107531932248852958231, 31710663473250717351, 2383725868422247259, 125194638395544027, 2203858420875663, 56739220660297] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3578.2.2
    · exact block3603.2.2
    · exact block3609.2.2
    · exact block3610.2.2
    · exact block3611.2.2
    · exact block3612.2.2


theorem block3614 : Check 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    29499175527076090336 29825368266332704677 30156812807580846446 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([14889012125395910184, 1457608195963272453, 116771724517290668, 4573803324477765, 25921198483501] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3615.1
    · exact block3616.1
    · exact block3617.1
    · exact block3618.1
    · exact block3619.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([15010926532743975429, 1477768672299064109, 118480464256943113, 4635765707695875, 26044398957104] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3615.2.1
    · exact block3616.2.1
    · exact block3617.2.1
    · exact block3618.2.1
    · exact block3619.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([15135057768049258670, 1498228323494832823, 120214805380761713, 4698575983588437, 26168184988381] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3615.2.2
    · exact block3616.2.2
    · exact block3617.2.2
    · exact block3618.2.2
    · exact block3619.2.2


theorem block3613 : Check 13 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    49125046328293739368 49709409311718840901 50302583943090774038 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([29499175527076090336, 2158263036168368310, 96541042024840227, 1262500309323373, 148843336011823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3614.1
    · exact block3620.1
    · exact block3621.1
    · exact block3622.1
    · exact block3623.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([29825368266332704677, 2186967135335924989, 97720969157195643, 1270191089224458, 147161754428639] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3614.2.1
    · exact block3620.2.1
    · exact block3621.2.1
    · exact block3622.2.1
    · exact block3623.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([30156812807580846446, 2216071787134598167, 98915595584042114, 1277954927611873, 145499170784474] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3614.2.2
    · exact block3620.2.2
    · exact block3621.2.2
    · exact block3622.2.2
    · exact block3623.2.2


theorem block3576 : Check 14 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    2111805206029517695235 2123606059321789475110 2135971918578976078753 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([1520109693214856533243, 49125046328293739368, 2388124968552864011, 57651140613241882, 3477672158605874, 929555245668356] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3577.1
    · exact block3613.1
    · exact block3624.1
    · exact block3625.1
    · exact block3626.1
    · exact block3627.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([1524914432197052917396, 49709409311718840901, 2416369442215087078, 58010781201800341, 3412259560857134, 903533060377112] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3577.2.1
    · exact block3613.2.1
    · exact block3624.2.1
    · exact block3625.2.1
    · exact block3626.2.1
    · exact block3627.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([1530181297118624726805, 50302583943090774038, 2444967894526432658, 58376351687317874, 3348180679038742, 878239346180499] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3577.2.2
    · exact block3613.2.2
    · exact block3624.2.2
    · exact block3625.2.2
    · exact block3626.2.2
    · exact block3627.2.2


theorem block3630 : Check 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    27046500688524948968 27344391023943434293 27646519529143844073 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([13726687051426834600, 1363014885911250240, 96606568800109236, 3035061275104062, 933612635050] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3631.1
    · exact block3632.1
    · exact block3633.1
    · exact block3634.1
    · exact block3635.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([13853596695409830509, 1380439055468709274, 97876872990004937, 3069436930418928, 934453150338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3631.2.1
    · exact block3632.2.1
    · exact block3633.2.1
    · exact block3634.2.1
    · exact block3635.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([13982426550604857273, 1398100311532766220, 99164203023656856, 3104207781197977, 935294422327] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3631.2.2
    · exact block3632.2.2
    · exact block3633.2.2
    · exact block3634.2.2
    · exact block3635.2.2


theorem block3629 : Check 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    43690807916601562960 44185638155508071109 44687155176823391737 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([27046500688524948968, 1866071020047928388, 70130076933347591, 880801244003290, 276973842796214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3630.1
    · exact block3636.1
    · exact block3637.1
    · exact block3638.1
    · exact block3639.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([27344391023943434293, 1888494601178205637, 70866830301577163, 878842803686960, 272714073947318] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3630.2.1
    · exact block3636.2.1
    · exact block3637.2.1
    · exact block3638.2.1
    · exact block3639.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([27646519529143844073, 1911199954709558575, 71611568357588631, 876939134916356, 268519818976783] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3630.2.2
    · exact block3636.2.2
    · exact block3637.2.2
    · exact block3638.2.2
    · exact block3639.2.2


theorem block3628 : Check 14 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    60373003376497959672 61022449771052039205 61680647442721089553 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([43690807916601562960, 1926372067430332245, 44784073151765034, 5544522158209212, 1186028484292697] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3629.1
    · exact block3640.1
    · exact block3641.1
    · exact block3642.1
    · exact block3643.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([44185638155508071109, 1946232057338353416, 44786670491131114, 5428048930796402, 1148593704031823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3629.2.1
    · exact block3640.2.1
    · exact block3641.2.1
    · exact block3642.2.1
    · exact block3643.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([44687155176823391737, 1966319309579015729, 44795149357703104, 5314273654825907, 1112340482891779] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3629.2.2
    · exact block3640.2.2
    · exact block3641.2.2
    · exact block3642.2.2
    · exact block3643.2.2


theorem block3575 : Check 15 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    2800202998616051084643 2818584282013155350496 2837635612252144789755 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([2111805206029517695235, 60373003376497959672, 1866844731298912144, 104542618467456797, 19498822533116266, 2207946548483184] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3576.1
    · exact block3628.1
    · exact block3644.1
    · exact block3645.1
    · exact block3646.1
    · exact block3647.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([2123606059321789475110, 61022449771052039205, 1874716830798247323, 102305104716304797, 18912676314738898, 2113414576002963] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3576.2.1
    · exact block3628.2.1
    · exact block3644.2.1
    · exact block3645.2.1
    · exact block3646.2.1
    · exact block3647.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([2135971918578976078753, 61680647442721089553, 1882862858479154144, 100128806480929161, 18345832879557896, 2022929936021411] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3576.2.2
    · exact block3628.2.2
    · exact block3644.2.2
    · exact block3645.2.2
    · exact block3646.2.2
    · exact block3647.2.2


theorem block3651 : Check 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    23725698787570500707 23971324129199125460 24220053535843809078 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([12352212655683587251, 1190598704630520033, 74625294118114003, 1798316491363468, 8956767774134] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3652.1
    · exact block3653.1
    · exact block3654.1
    · exact block3655.1
    · exact block3656.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([12466731568821988868, 1204346975397825918, 75483502910737048, 1814680559313847, 8931839924812] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3652.2.1
    · exact block3653.2.1
    · exact block3654.2.1
    · exact block3655.2.1
    · exact block3656.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([12582764924923824206, 1218263232482584493, 76351748692455320, 1831195960535446, 8906981452936] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3652.2.2
    · exact block3653.2.2
    · exact block3654.2.2
    · exact block3655.2.2
    · exact block3656.2.2


theorem block3650 : Check 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    36973450150631653699 37356226961104736564 37743625471572979630 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([23725698787570500707, 1508568589993280639, 47430881120716259, 1064606990481298, 424629532644758] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3651.1
    · exact block3657.1
    · exact block3658.1
    · exact block3659.1
    · exact block3660.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([23971324129199125460, 1524569093726820294, 47832780467317278, 1053075592582165, 416558244550300] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3651.2.1
    · exact block3657.2.1
    · exact block3658.2.1
    · exact block3659.2.1
    · exact block3660.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([24220053535843809078, 1540746910080499976, 48238501585613559, 1041699095117309, 408640374168215] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3651.2.2
    · exact block3657.2.2
    · exact block3658.2.2
    · exact block3659.2.2
    · exact block3660.2.2


theorem block3649 : Check 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    49978772332980533603 50445761897995889636 50918857887423622838 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([36973450150631653699, 1467607096354330625, 41061266491983175, 8012027989140667, 1413132503383585] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3650.1
    · exact block3661.1
    · exact block3662.1
    · exact block3663.1
    · exact block3664.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([37356226961104736564, 1479960436471739564, 40727941918075468, 7829642435291862, 1364517572130359] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3650.2.1
    · exact block3661.2.1
    · exact block3662.2.1
    · exact block3663.2.1
    · exact block3664.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([37743625471572979630, 1492450242656961516, 40403724128587619, 7651871682813869, 1317575103675276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3650.2.2
    · exact block3661.2.2
    · exact block3662.2.2
    · exact block3663.2.2
    · exact block3664.2.2


theorem block3648 : Check 15 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    66573783648418596699 66921805367089368324 67281510346052853798 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([49978772332980533603, 1564395543130441191, 137063164030286122, 23525144153634787, 2345401296959591] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3649.1
    · exact block3665.1
    · exact block3666.1
    · exact block3667.1
    · exact block3668.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([50445761897995889636, 1562531407266164769, 133786322429410847, 22782777206984117, 2241975127175529] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3649.2.1
    · exact block3665.2.1
    · exact block3666.2.1
    · exact block3667.2.1
    · exact block3668.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([50918857887423622838, 1560976472945303612, 130601826386309472, 22065846413262675, 2143109785685571] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3649.2.2
    · exact block3665.2.2
    · exact block3666.2.2
    · exact block3667.2.2
    · exact block3668.2.2


theorem block3574 : Check 16 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    3613022151523682929689 3631893264551650389976 3651649710261099144463 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([2800202998616051084643, 66573783648418596699, 2865068139401143891, 365917742602314555, 39148358606469214, 2290710959294403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3575.1
    · exact block3648.1
    · exact block3669.1
    · exact block3670.1
    · exact block3671.1
    · exact block3672.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([2818584282013155350496, 66921805367089368324, 2814678612993903290, 355183197707899183, 37737764728402449, 2190854779409190] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3575.2.1
    · exact block3648.2.1
    · exact block3669.2.1
    · exact block3670.2.1
    · exact block3671.2.1
    · exact block3672.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([2837635612252144789755, 67281510346052853798, 2765930655191402847, 344803302429196066, 36380661226961470, 2095351508659374] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3575.2.2
    · exact block3648.2.2
    · exact block3669.2.2
    · exact block3670.2.2
    · exact block3671.2.2
    · exact block3672.2.2


theorem block3677 : Check 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    19980175871740048485 20168014673644293929 20357958926419980609 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([10761581400921468165, 984705287139003361, 54551020440184623, 970257750942883, 42464694496889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3678.1
    · exact block3679.1
    · exact block3680.1
    · exact block3681.1
    · exact block3682.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([10855512510478322329, 994805022663733615, 55088592961043353, 976888327755372, 42207768930644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3678.2.1
    · exact block3679.2.1
    · exact block3680.2.1
    · exact block3681.2.1
    · exact block3682.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([10950545177402122441, 1005013899555427357, 55631549743491928, 983566261407395, 41952397849775] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3678.2.2
    · exact block3679.2.2
    · exact block3680.2.2
    · exact block3681.2.2
    · exact block3682.2.2


theorem block3676 : Check 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    30047998728803827333 30324217787554181817 30603423210848121401 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([19980175871740048485, 1157025119636437755, 31184929431464099, 1690061225049614, 568852150971924] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3677.1
    · exact block3683.1
    · exact block3684.1
    · exact block3685.1
    · exact block3686.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([20168014673644293929, 1167652035175613239, 31365481576969911, 1666049262618735, 556356140869037] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3677.2.1
    · exact block3683.2.1
    · exact block3684.2.1
    · exact block3685.2.1
    · exact block3686.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([20357958926419980609, 1178381481661774681, 31547884326332792, 1642407912492743, 544134631386785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3677.2.2
    · exact block3683.2.2
    · exact block3684.2.2
    · exact block3685.2.2
    · exact block3686.2.2


theorem block3675 : Check 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    40207828079274146845 40511311072460526409 40819084799562815585 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([30047998728803827333, 1087826525619624722, 45706114906653413, 10468148419599439, 1580602395403611] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3676.1
    · exact block3687.1
    · exact block3688.1
    · exact block3689.1
    · exact block3690.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([30324217787554181817, 1094350064668231605, 45043235324013403, 10215146403741085, 1523152179028460] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3676.2.1
    · exact block3687.2.1
    · exact block3688.2.1
    · exact block3689.2.1
    · exact block3690.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([30603423210848121401, 1100960726354015067, 44395229635915728, 9968925777949109, 1467790107889043] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3676.2.2
    · exact block3687.2.2
    · exact block3688.2.2
    · exact block3689.2.2
    · exact block3690.2.2


theorem block3674 : Check 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    56464319349777658741 56552305999698496529 56651753595541275473 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([40207828079274146845, 1403094678087930267, 172636581383211432, 26581327009405227, 2365839268876758] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3675.1
    · exact block3691.1
    · exact block3692.1
    · exact block3693.1
    · exact block3694.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([40511311072460526409, 1392728692436545109, 168332143593831548, 25719276405211104, 2261068532931048] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3675.2.1
    · exact block3691.2.1
    · exact block3692.2.1
    · exact block3693.2.1
    · exact block3694.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([40819084799562815585, 1382757888777160860, 164151540232397334, 24887303731323939, 2160937548829434] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3675.2.2
    · exact block3691.2.2
    · exact block3692.2.2
    · exact block3693.2.2
    · exact block3694.2.2


theorem block3673 : Check 16 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    93158442572675440677 92362532091044795465 91606132407341482361 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([56464319349777658741, 3160257970984521914, 420579713680341576, 40170219304148865, 2043706810040320] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3674.1
    · exact block3695.1
    · exact block3696.1
    · exact block3697.1
    · exact block3698.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([56552305999698496529, 3092745968029242635, 408225198076091308, 38734447738509191, 1959454103367022] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3674.2.1
    · exact block3695.2.1
    · exact block3696.2.1
    · exact block3697.2.1
    · exact block3698.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([56651753595541275473, 3027300060019031736, 396277030609880693, 37352212530908837, 1878674751358349] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3674.2.2
    · exact block3695.2.2
    · exact block3696.2.2
    · exact block3697.2.2
    · exact block3698.2.2


theorem block3573 : Check 17 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    4879536099160204734803 4881309439719300924482 4884653899187838271817 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([3613022151523682929689, 93158442572675440677, 6941741612609824041, 676933834271378513, 38555638315477969, 646862450809942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3574.1
    · exact block3673.1
    · exact block3699.1
    · exact block3700.1
    · exact block3701.1
    · exact block3702.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([3631893264551650389976, 92362532091044795465, 6756559615909806276, 656544969912752726, 37308211987603663, 631720899431803] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3574.2.1
    · exact block3673.2.1
    · exact block3699.2.1
    · exact block3700.2.1
    · exact block3701.2.1
    · exact block3702.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([3651649710261099144463, 91606132407341482361, 6577229508840170522, 636822359080947655, 36101923654843768, 616933776692782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3574.2.2
    · exact block3673.2.2
    · exact block3699.2.2
    · exact block3700.2.2
    · exact block3701.2.2
    · exact block3702.2.2


theorem block3708 : Check 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    16379639409318359215 16516907567469426084 16655542704100460054 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([9144620741649797215, 786410759762143732, 38559720206943456, 527541885179076, 88622767439923] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3709.1
    · exact block3710.1
    · exact block3711.1
    · exact block3712.1
    · exact block3713.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([9217279526103376876, 793514694136884030, 38881675327413365, 529521666812204, 87849192191605] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3709.2.1
    · exact block3710.2.1
    · exact block3711.2.1
    · exact block3712.2.1
    · exact block3713.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([9290699705714342974, 800686049523301319, 39206366621264198, 531515168108117, 87082369369127] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3709.2.2
    · exact block3710.2.2
    · exact block3711.2.2
    · exact block3712.2.2
    · exact block3713.2.2


theorem block3707 : Check 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    23880254654286625247 24071008600420225388 24263643632698252286 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([16379639409318359215, 861172364628903401, 21640728480895753, 2526361817710348, 688454139300601] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3708.1
    · exact block3714.1
    · exact block3715.1
    · exact block3716.1
    · exact block3717.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([16516907567469426084, 867920881542670274, 21683150186893891, 2487156635642376, 671835236464231] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3708.2.1
    · exact block3714.2.1
    · exact block3715.2.1
    · exact block3716.2.1
    · exact block3717.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([16655542704100460054, 874726278074325576, 21726870694110715, 2448622727132948, 655617504767258] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3708.2.2
    · exact block3714.2.2
    · exact block3715.2.2
    · exact block3716.2.2
    · exact block3717.2.2


theorem block3706 : Check 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    32188620158777173095 32364127466894041724 32542907772531349614 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([23880254654286625247, 819064953998066051, 55366240216847972, 12510069399982640, 1670867906388977] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3707.1
    · exact block3718.1
    · exact block3719.1
    · exact block3720.1
    · exact block3721.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([24071008600420225388, 821466189405914313, 54391177578830145, 12195804401015050, 1608459281381047] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3707.2.1
    · exact block3718.2.1
    · exact block3719.2.1
    · exact block3720.2.1
    · exact block3721.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([24263643632698252286, 823937095322089064, 53437733761062694, 11890239377295497, 1548381682339016] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3707.2.2
    · exact block3718.2.2
    · exact block3719.2.2
    · exact block3720.2.2
    · exact block3721.2.2


theorem block3705 : Check 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    48929385648766479967 48812861703715355436 48708236397819783230 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([32188620158777173095, 1362826939972853786, 204041920077629757, 28274910886434194, 2271671248591763] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3706.1
    · exact block3722.1
    · exact block3723.1
    · exact block3724.1
    · exact block3725.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([32364127466894041724, 1345618550844322350, 198905659506845526, 27352538413556727, 2173048291789189] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3706.2.1
    · exact block3722.2.1
    · exact block3723.2.1
    · exact block3724.2.1
    · exact block3725.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([32542907772531349614, 1328906728111442991, 193917622630129661, 26462267050304111, 2078706979002892] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3706.2.2
    · exact block3722.2.2
    · exact block3723.2.2
    · exact block3724.2.2
    · exact block3725.2.2


theorem block3704 : Check 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    88930931807915382951 87812821722026516364 86737266935201648022 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([48929385648766479967, 3476627583920374457, 454683059403862740, 39027863150595884, 1702527579633330] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3705.1
    · exact block3726.1
    · exact block3727.1
    · exact block3728.1
    · exact block3729.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([48812861703715355436, 3396374038674784234, 441547482281913640, 37675455036440572, 1638348311303837] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3705.2.1
    · exact block3726.2.1
    · exact block3727.2.1
    · exact block3728.2.1
    · exact block3729.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([48708236397819783230, 3318487144738951710, 428834084326800501, 36371560676142958, 1576588374404027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3705.2.2
    · exact block3726.2.2
    · exact block3727.2.2
    · exact block3728.2.2
    · exact block3729.2.2


theorem block3703 : Check 17 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
    166065480506051528727 162862188898709220716 159765287720065221486 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([88930931807915382951, 7477946265592465751, 676598244112824431, 33364295125355971, 310204417327647] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3704.1
    · exact block3730.1
    · exact block3731.1
    · exact block3732.1
    · exact block3733.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([87812821722026516364, 7279951230829508965, 657050355346967983, 32364571175110814, 305157757240937] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3704.2.1
    · exact block3730.2.1
    · exact block3731.2.1
    · exact block3732.2.1
    · exact block3733.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 19 1 (many cos48 48 20 1 start)))
      (fun i => ([86737266935201648022, 7087988960442456622, 638110692417521283, 31395293503050065, 300193200362976] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3704.2.2
    · exact block3730.2.2
    · exact block3731.2.2
    · exact block3732.2.2
    · exact block3733.2.2


theorem block3572 : Check 18 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
    7087843812895282396225 7043172089772220602074 7001553557241133024413 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([4879536099160204734803, 166065480506051528727, 12242880341607327203, 708145656272881309, 15819119407955762, 641029868822511] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3573.1
    · exact block3703.1
    · exact block3734.1
    · exact block3735.1
    · exact block3736.1
    · exact block3737.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([4881309439719300924482, 162862188898709220716, 11919600473757304290, 689956721377145164, 15490025285637769, 656324453520756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3573.2.1
    · exact block3703.2.1
    · exact block3734.2.1
    · exact block3735.2.1
    · exact block3736.2.1
    · exact block3737.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 19 1 (many cos48 48 20 1 start))
      (fun i => ([4884653899187838271817, 159765287720065221486, 11605772576079928945, 672261459849268623, 15168219185697375, 671983957753128] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3573.2.2
    · exact block3703.2.2
    · exact block3734.2.2
    · exact block3735.2.2
    · exact block3736.2.2
    · exact block3737.2.2


theorem block3744 : Check 12 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    13346897661902403160 13446065568925949108 13546119129002943635 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([7709161976996612432, 621494673654973370, 27166047599390245, 363784572835027, 134502934369814] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3745.1
    · exact block3746.1
    · exact block3747.1
    · exact block3748.1
    · exact block3749.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([7764127601748313428, 626448637470311425, 27357931559578827, 363424428317111, 133058017444055] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3745.2.1
    · exact block3746.2.1
    · exact block3747.2.1
    · exact block3748.2.1
    · exact block3749.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([7819613560695115251, 631444024898573351, 27551206099088267, 363073899288035, 131628622744128] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3745.2.2
    · exact block3746.2.2
    · exact block3747.2.2
    · exact block3748.2.2
    · exact block3749.2.2


theorem block3743 : Check 13 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    19005851106915757128 19135757638923271444 19266881964551354707 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([13346897661902403160, 640704025633267383, 17259273417903657, 3336551582887708, 770564204070030] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3744.1
    · exact block3750.1
    · exact block3751.1
    · exact block3752.1
    · exact block3753.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([13446065568925949108, 644938500359198851, 17214026094100687, 3282282966973490, 750899120135210] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3744.2.1
    · exact block3750.2.1
    · exact block3751.2.1
    · exact block3752.2.1
    · exact block3753.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([13546119129002943635, 649205156415207191, 17170242928836571, 3228999362245061, 731735896427118] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3744.2.2
    · exact block3750.2.2
    · exact block3751.2.2
    · exact block3752.2.2
    · exact block3753.2.2


theorem block3742 : Check 14 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    26283801170370807040 26369022822790174140 26457035139474183859 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([19005851106915757128, 653020081016632119, 65943104180484068, 13881483568932041, 1684215049034376] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3743.1
    · exact block3754.1
    · exact block3755.1
    · exact block3756.1
    · exact block3757.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([19135757638923271444, 652682938094873019, 64709062994556892, 13526474262248584, 1621061927912403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3743.2.1
    · exact block3754.2.1
    · exact block3755.2.1
    · exact block3756.2.1
    · exact block3757.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([19266881964551354707, 652415435667877950, 63502516937309010, 13181401664648975, 1560276863476382] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3743.2.2
    · exact block3754.2.2
    · exact block3755.2.2
    · exact block3756.2.2
    · exact block3757.2.2


theorem block3741 : Check 15 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    43763730311844573136 43506485041878777380 43261555042378294939 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([26283801170370807040, 1388958734682914231, 225880715626358301, 28552993662077674, 2089143236960466] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3742.1
    · exact block3758.1
    · exact block3759.1
    · exact block3760.1
    · exact block3761.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([26369022822790174140, 1366895547338960416, 220248863712625821, 27634116967767414, 2002085519083935] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3742.2.1
    · exact block3758.2.1
    · exact block3759.2.1
    · exact block3760.2.1
    · exact block3761.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([26457035139474183859, 1345409364649749120, 214777355852401087, 26746561100869014, 1918655626292724] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3742.2.2
    · exact block3758.2.2
    · exact block3759.2.2
    · exact block3760.2.2
    · exact block3761.2.2


theorem block3740 : Check 16 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    85829812418379846304 84524819050721655300 83262911129134746747 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([43763730311844573136, 3716247514020189228, 464954066029794598, 36125867455420618, 1323540692826826] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3741.1
    · exact block3762.1
    · exact block3763.1
    · exact block3764.1
    · exact block3765.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([43506485041878777380, 3629139408673199037, 451948770124973337, 34936782972386732, 1279450083846882] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3741.2.1
    · exact block3762.2.1
    · exact block3763.2.1
    · exact block3764.2.1
    · exact block3765.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([43261555042378294939, 3544507719147611799, 439345443138201415, 33787951446286634, 1236828248596948] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3741.2.2
    · exact block3762.2.2
    · exact block3763.2.2
    · exact block3764.2.2
    · exact block3765.2.2


theorem block3739 : Check 17 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    163614572457839077800 160290593382152045388 157068332526470743171 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([85829812418379846304, 7689028095270253596, 641797542424405497, 27128574414030076, 79992366406773] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3740.1
    · exact block3766.1
    · exact block3767.1
    · exact block3768.1
    · exact block3769.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([84524819050721655300, 7492054504817118606, 624313032007657565, 26392383222335508, 79328849682714] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3740.2.1
    · exact block3766.2.1
    · exact block3767.2.1
    · exact block3768.2.1
    · exact block3769.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([83262911129134746747, 7300799912314940564, 607338157850061425, 25676486782136500, 78670836664357] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3740.2.2
    · exact block3766.2.2
    · exact block3767.2.2
    · exact block3768.2.2
    · exact block3769.2.2


theorem block3738 : Check 18 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
    274427469843811230584 268362630917244789188 262473960942475611723 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([163614572457839077800, 11949006499291475267, 617620602536994543, 11687217747227782, 1497497677574537] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3739.1
    · exact block3770.1
    · exact block3771.1
    · exact block3772.1
    · exact block3773.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([160290593382152045388, 11650558282020050319, 603065254998007496, 11536436923566691, 1552448589126702] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3739.2.1
    · exact block3770.2.1
    · exact block3771.2.1
    · exact block3772.2.1
    · exact block3773.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 2 (many cos48 48 20 1 start))
      (fun i => ([157068332526470743171, 11360310269399717039, 588871892086346002, 11389693618975892, 1609415932974978] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3739.2.2
    · exact block3770.2.2
    · exact block3771.2.2
    · exact block3772.2.2
    · exact block3773.2.2


theorem block2943 : Check 19 6 (many cos48 48 20 1 start)
    833525748232980521902141 876932273541235737000769 929503326154832767407466 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 6 (many cos48 48 20 1 start)
      (fun i => ([729527645330383044790913, 7087843812895282396225, 274427469843811230584, 14696613223314513724, 497564535378194871, 35091732321149843, 11214693729137293] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2944.1
    · exact block3572.1
    · exact block3738.1
    · exact block3774.1
    · exact block3775.1
    · exact block3776.1
    · exact block3777.1
  · refine merge cos48 48 (charge 2240 4 2) 18 6 (many cos48 48 20 1 start)
      (fun i => ([773887847277829954037849, 7043172089772220602074, 268362630917244789188, 14364918590265039224, 492705119627673204, 37369908718009918, 12376648086603714] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2944.2.1
    · exact block3572.2.1
    · exact block3738.2.1
    · exact block3774.2.1
    · exact block3775.2.1
    · exact block3776.2.1
    · exact block3777.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 6 (many cos48 48 20 1 start)
      (fun i => ([827363892593578177452442, 7001553557241133024413, 262473960942475611723, 14041707180810628772, 488174354441734998, 39812751535903813, 13658992528850368] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block2944.2.2
    · exact block3572.2.2
    · exact block3738.2.2
    · exact block3774.2.2
    · exact block3775.2.2
    · exact block3776.2.2
    · exact block3777.2.2


theorem block3788 : Check 9 5 (many cos48 48 20 2 start)
    452260259783403369212 453992348916736188636 455972791022319044116 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 20 2 start)
      (fun i => ([300846791137312927934, 12360832523783712123, 662518447705255012, 15961690332143860, 289495163218395, 134708137941849] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3789.1
    · exact block3790.1
    · exact block3791.1
    · exact block3792.1
    · exact block3793.1
    · exact block3794.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 20 2 start)
      (fun i => ([304402835877327031312, 12209369276074365146, 655035729483967661, 15834049441727343, 291370448478479, 136172127822927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3789.2.1
    · exact block3790.2.1
    · exact block3791.2.1
    · exact block3792.2.1
    · exact block3793.2.1
    · exact block3794.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 20 2 start)
      (fun i => ([308183647620648708346, 12059911571157573377, 647639030246047684, 15707510316334063, 293259875565160, 137652028148650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3789.2.2
    · exact block3790.2.2
    · exact block3791.2.2
    · exact block3792.2.2
    · exact block3793.2.2
    · exact block3794.2.2


theorem block3787 : Check 10 5 (many cos48 48 20 2 start)
    615676863663781491174 615733219720897002584 616057414521974839686 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 20 2 start)
      (fun i => ([452260259783403369212, 14665994052713647585, 382202560401502452, 14702092190383448, 3469316565973374, 464007396031321] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3788.1
    · exact block3795.1
    · exact block3796.1
    · exact block3797.1
    · exact block3798.1
    · exact block3799.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 20 2 start)
      (fun i => ([453992348916736188636, 14507320657356191086, 379580073924253004, 14846962203457556, 3519439755366625, 473409903839014] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3788.2.1
    · exact block3795.2.1
    · exact block3796.2.1
    · exact block3797.2.1
    · exact block3798.2.1
    · exact block3799.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 20 2 start)
      (fun i => ([455972791022319044116, 14350463181212962189, 376985347138253420, 14993684803787261, 3570336544656318, 483002941267205] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3788.2.2
    · exact block3795.2.2
    · exact block3796.2.2
    · exact block3797.2.2
    · exact block3798.2.2
    · exact block3799.2.2


theorem block3786 : Check 11 5 (many cos48 48 20 2 start)
    777563145301460988018 776854188597886229896 776430291521855474416 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 20 2 start)
      (fun i => ([615676863663781491174, 13744213901858981618, 460507033167027853, 67574009483155187, 7534347098924786, 474773932567772] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3787.1
    · exact block3800.1
    · exact block3801.1
    · exact block3802.1
    · exact block3803.1
    · exact block3804.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 20 2 start)
      (fun i => ([615733219720897002584, 13642744065465326844, 464433184667394301, 68585838891780207, 7672868868798330, 484506712309496] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3787.2.1
    · exact block3800.2.1
    · exact block3801.2.1
    · exact block3802.2.1
    · exact block3803.2.1
    · exact block3804.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 20 2 start)
      (fun i => ([616057414521974839686, 13542572156211379609, 468427151056655396, 69614104161427525, 7813987677420066, 494439012275485] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3787.2.2
    · exact block3800.2.2
    · exact block3801.2.2
    · exact block3802.2.2
    · exact block3803.2.2
    · exact block3804.2.2


theorem block3785 : Check 12 5 (many cos48 48 20 2 start)
    1001983867368113644994 1002479766902664346100 1003294769275875212814 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 20 2 start)
      (fun i => ([777563145301460988018, 16489368728514840368, 1234052923347196640, 120695337089268132, 6322380083886671, 109389805125108] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3786.1
    · exact block3805.1
    · exact block3806.1
    · exact block3807.1
    · exact block3808.1
    · exact block3809.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 20 2 start)
      (fun i => ([776854188597886229896, 16524991723019378146, 1251335433391397715, 122562282113763903, 6421580408217483, 110460536559852] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3786.2.1
    · exact block3805.2.1
    · exact block3806.2.1
    · exact block3807.2.1
    · exact block3808.2.1
    · exact block3809.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 20 2 start)
      (fun i => ([776430291521855474416, 16562694062685763163, 1268886139656072156, 124459182725147235, 6522344836923416, 111541748549014] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3786.2.2
    · exact block3805.2.2
    · exact block3806.2.2
    · exact block3807.2.2
    · exact block3808.2.2
    · exact block3809.2.2


theorem block3810 : Check 12 4 (many cos48 48 13 1 (many cos48 48 20 2 start))
    28226718974000732181 28499477996678601802 28777001117309702573 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 20 2 start))
      (fun i => ([14755241632858320429, 1320352162713992974, 114483342319526231, 5009531345523660, 47176294067581] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3811.1
    · exact block3812.1
    · exact block3813.1
    · exact block3814.1
    · exact block3815.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 20 2 start))
      (fun i => ([14840650317373967154, 1338447269773999340, 116163744016169151, 5080000003832081, 47479037622107] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3811.2.1
    · exact block3812.2.1
    · exact block3813.2.1
    · exact block3814.2.1
    · exact block3815.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 20 2 start))
      (fun i => ([14928035728109761685, 1356810686318085854, 117869516530961473, 5151467572771977, 47783723967215] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3811.2.2
    · exact block3812.2.2
    · exact block3813.2.2
    · exact block3814.2.2
    · exact block3815.2.2


theorem block3784 : Check 13 5 (many cos48 48 20 2 start)
    1374274509531213945636 1378690266504179240800 1383489363678567141176 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 20 2 start)
      (fun i => ([1001983867368113644994, 28226718974000732181, 2046057418448559402, 100695854091551515, 1531166351689877, 93564052852856] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3785.1
    · exact block3810.1
    · exact block3816.1
    · exact block3817.1
    · exact block3818.1
    · exact block3819.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 20 2 start)
      (fun i => ([1002479766902664346100, 28499477996678601802, 2073331630018212311, 101950213248700249, 1543377181548128, 92724986891065] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3785.2.1
    · exact block3810.2.1
    · exact block3816.2.1
    · exact block3817.2.1
    · exact block3818.2.1
    · exact block3819.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 20 2 start)
      (fun i => ([1003294769275875212814, 28777001117309702573, 2100988658910011875, 103220506348168844, 1555697188551433, 91893445525171] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3785.2.2
    · exact block3810.2.2
    · exact block3816.2.2
    · exact block3817.2.2
    · exact block3818.2.2
    · exact block3819.2.2


theorem block3821 : Check 12 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
    26561022574109887217 26838587571993346429 27120308821868623719 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
      (fun i => ([13574286177151518329, 1309120139548664374, 99996432456378129, 3553949742960131, 8406865078413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3822.1
    · exact block3823.1
    · exact block3824.1
    · exact block3825.1
    · exact block3826.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
      (fun i => ([13682659855876508285, 1326054014456523857, 101344240518020821, 3596842327466232, 8429597076760] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3822.2.1
    · exact block3823.2.1
    · exact block3824.2.1
    · exact block3825.2.1
    · exact block3826.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
      (fun i => ([13792853163643702143, 1343222156770199664, 102710619728882769, 3640259135045814, 8452390541985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3822.2.2
    · exact block3823.2.2
    · exact block3824.2.2
    · exact block3825.2.2
    · exact block3826.2.2


theorem block3820 : Check 13 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
    43420369607365774073 43902243057233473541 44390870964359391815 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
      (fun i => ([26561022574109887217, 1870856360538068436, 77468499338770375, 938781826750006, 200696647803136] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3821.1
    · exact block3827.1
    · exact block3828.1
    · exact block3829.1
    · exact block3830.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
      (fun i => ([26838587571993346429, 1893833230170336109, 78321201844300702, 940991911857786, 198066152173265] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3821.2.1
    · exact block3827.2.1
    · exact block3828.2.1
    · exact block3829.2.1
    · exact block3830.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 20 2 start))
      (fun i => ([27120308821868623719, 1917105826132417597, 79183506479913187, 943245492803957, 195470133986513] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3821.2.2
    · exact block3827.2.2
    · exact block3828.2.2
    · exact block3829.2.2
    · exact block3830.2.2


theorem block3783 : Check 14 5 (many cos48 48 20 2 start)
    1892501587326361367414 1902598054237700790154 1913155887784986899462 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 20 2 start)
      (fun i => ([1374274509531213945636, 43420369607365774073, 1997806163196077277, 46754824193990715, 4232714103491770, 1004129057749724] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3784.1
    · exact block3820.1
    · exact block3831.1
    · exact block3832.1
    · exact block3833.1
    · exact block3834.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 20 2 start)
      (fun i => ([1378690266504179240800, 43902243057233473541, 2019241817412619295, 46905849682450264, 4150234234395438, 974929729199562] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3784.2.1
    · exact block3820.2.1
    · exact block3831.2.1
    · exact block3832.2.1
    · exact block3833.2.1
    · exact block3834.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 20 2 start)
      (fun i => ([1383489363678567141176, 44390870964359391815, 2040925624612809639, 47061724947690459, 4069511733037480, 946579495475608] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3784.2.2
    · exact block3820.2.2
    · exact block3831.2.2
    · exact block3832.2.2
    · exact block3833.2.2
    · exact block3834.2.2


theorem block3837 : Check 12 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
    24031977480372350049 24279038725806323521 24529360670941764308 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([12418763825399913289, 1200941079315874952, 80598661477967913, 2227989546116589, 1342468654774] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3838.1
    · exact block3839.1
    · exact block3840.1
    · exact block3841.1
    · exact block3842.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([12527979964847765609, 1215185729681706796, 81564564342216347, 2250060092301266, 1341021129419] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3838.2.1
    · exact block3839.2.1
    · exact block3840.2.1
    · exact block3841.2.1
    · exact block3842.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([12638731932418597676, 1229609733188725025, 82542256250934226, 2272352805884598, 1339575164867] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3838.2.2
    · exact block3839.2.2
    · exact block3840.2.2
    · exact block3841.2.2
    · exact block3842.2.2


theorem block3836 : Check 13 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
    38028343343464603985 38426414198508337705 38829469663117356132 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([24031977480372350049, 1582043459518060528, 54442491262577554, 873735680367117, 339928429635042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3837.1
    · exact block3843.1
    · exact block3844.1
    · exact block3845.1
    · exact block3846.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([24279038725806323521, 1599449431718319825, 54944983016390840, 867317571125484, 334141517878746] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3837.2.1
    · exact block3843.2.1
    · exact block3844.2.1
    · exact block3845.2.1
    · exact block3846.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([24529360670941764308, 1617055596743234043, 55452393213804739, 860985348324995, 328453122000369] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3837.2.2
    · exact block3843.2.2
    · exact block3844.2.2
    · exact block3845.2.2
    · exact block3846.2.2


theorem block3835 : Check 14 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
    51842063836496867329 52346043074209577025 52856537391598740060 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([38028343343464603985, 1579384483945649512, 39579153608362556, 6523551454724573, 1249455519698723] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3836.1
    · exact block3847.1
    · exact block3848.1
    · exact block3849.1
    · exact block3850.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([38426414198508337705, 1593770426787563588, 39410484656495623, 6383434613709662, 1208995125382905] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3836.2.1
    · exact block3847.2.1
    · exact block3848.2.1
    · exact block3849.2.1
    · exact block3850.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 20 2 start))
      (fun i => ([38829469663117356132, 1608311968855119049, 39248394658102214, 6246655839397568, 1169844936578514] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3836.2.2
    · exact block3847.2.2
    · exact block3848.2.2
    · exact block3849.2.2
    · exact block3850.2.2


theorem block3782 : Check 15 5 (many cos48 48 20 2 start)
    2485579891878359238944 2500546100606130106108 2516056442711610981142 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 20 2 start)
      (fun i => ([1892501587326361367414, 51842063836496867329, 1593582305095106956, 115003761351210966, 20564345420848110, 2153920045631060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3783.1
    · exact block3835.1
    · exact block3851.1
    · exact block3852.1
    · exact block3853.1
    · exact block3854.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 20 2 start)
      (fun i => ([1902598054237700790154, 52346043074209577025, 1595796904721414551, 112425779192199459, 19945839013842846, 2062811906049352] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3783.2.1
    · exact block3835.2.1
    · exact block3851.2.1
    · exact block3852.2.1
    · exact block3853.2.1
    · exact block3854.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 20 2 start)
      (fun i => ([1913155887784986899462, 52856537391598740060, 1598268682457093611, 109917586625327734, 19347611768091518, 1975557527481140] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3783.2.2
    · exact block3835.2.2
    · exact block3851.2.2
    · exact block3852.2.2
    · exact block3853.2.2
    · exact block3854.2.2


theorem block3858 : Check 12 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
    20732947313783586399 20931131279808728623 21131627475455200160 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([11032853727698486287, 1026466640323990849, 60358054068264117, 1230201871601332, 25044122724493] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3859.1
    · exact block3860.1
    · exact block3861.1
    · exact block3862.1
    · exact block3863.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([11128537124981620943, 1037366735613419480, 60982998550387514, 1239670683854793, 24927676693633] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3859.2.1
    · exact block3860.2.1
    · exact block3861.2.1
    · exact block3862.2.1
    · exact block3863.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([11225394854097154048, 1048389031195632260, 61614522478873718, 1249213873328428, 24811772094319] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3859.2.2
    · exact block3860.2.2
    · exact block3861.2.2
    · exact block3862.2.2
    · exact block3863.2.2


theorem block3857 : Check 13 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
    31618000422793556767 31917237950039921575 32219818042046262768 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([20732947313783586399, 1246777442245759386, 35840277467618204, 1337300601449937, 492080785916275] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3858.1
    · exact block3864.1
    · exact block3865.1
    · exact block3866.1
    · exact block3867.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([20931131279808728623, 1258756307926638105, 36087767826511314, 1319920962297886, 482019261767764] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3858.2.1
    · exact block3864.2.1
    · exact block3865.2.1
    · exact block3866.2.1
    · exact block3867.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([21131627475455200160, 1270855697851136317, 36337545724092977, 1302789717843495, 472163464546799] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3858.2.2
    · exact block3864.2.2
    · exact block3865.2.2
    · exact block3866.2.2
    · exact block3867.2.2


theorem block3856 : Check 14 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
    42396787449144503991 42742458068495217071 43092709375492240744 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([31618000422793556767, 1184186872630309269, 41288456188113550, 9095803254984132, 1456462039640978] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3857.1
    · exact block3868.1
    · exact block3869.1
    · exact block3870.1
    · exact block3871.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([31917237950039921575, 1192423583816495063, 40792537829762836, 8885025553036831, 1405607644490521] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3857.2.1
    · exact block3868.2.1
    · exact block3869.2.1
    · exact block3870.2.1
    · exact block3871.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([32219818042046262768, 1200755804928202841, 40307952955156062, 8679673771177121, 1356528901183868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3857.2.2
    · exact block3868.2.2
    · exact block3869.2.2
    · exact block3870.2.2
    · exact block3871.2.2


theorem block3855 : Check 15 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
    57986393196588852287 58166172924880137847 58356488453404043768 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([42396787449144503991, 1393868864303310220, 151079315737335827, 24276026473877894, 2244900509857130] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3856.1
    · exact block3872.1
    · exact block3873.1
    · exact block3874.1
    · exact block3875.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([42742458068495217071, 1387299069883406496, 147437806257122791, 23513965572014388, 2148003052641338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3856.2.1
    · exact block3872.2.1
    · exact block3873.2.1
    · exact block3874.2.1
    · exact block3875.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 20 2 start))
      (fun i => ([43092709375492240744, 1381056549812537712, 143898109902138978, 22777732297197874, 2055288015614618] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3856.2.2
    · exact block3872.2.2
    · exact block3873.2.2
    · exact block3874.2.2
    · exact block3875.2.2


theorem block3781 : Check 16 5 (many cos48 48 20 2 start)
    3214564476406899495758 3228085451536401616866 3242356911585778432366 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 20 2 start)
      (fun i => ([2485579891878359238944, 57986393196588852287, 2891935605270794941, 379603614920554998, 37642802117559843, 1984843399085907] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3782.1
    · exact block3855.1
    · exact block3876.1
    · exact block3877.1
    · exact block3878.1
    · exact block3879.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 20 2 start)
      (fun i => ([2500546100606130106108, 58166172924880137847, 2835304061965784748, 368725754404573721, 36330813733778733, 1904179742829564] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3782.2.1
    · exact block3855.2.1
    · exact block3876.2.1
    · exact block3877.2.1
    · exact block3878.2.1
    · exact block3879.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 20 2 start)
      (fun i => ([2516056442711610981142, 58356488453404043768, 2780399868936230409, 358197486723085051, 35066665363530861, 1826794242141382] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3782.2.2
    · exact block3855.2.2
    · exact block3876.2.2
    · exact block3877.2.2
    · exact block3878.2.2
    · exact block3879.2.2


theorem block3884 : Check 12 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
    17138381216258920429 17285560170015050650 17434254024088529479 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([9462925574390579133, 829011230244180084, 42585542712817316, 630941312249411, 70165800956493] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3885.1
    · exact block3886.1
    · exact block3887.1
    · exact block3888.1
    · exact block3889.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([9539119755997126722, 836755075265179369, 42958148566285474, 634072412474794, 69620569152762] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3885.2.1
    · exact block3886.2.1
    · exact block3887.2.1
    · exact block3888.2.1
    · exact block3889.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([9616139928200390215, 844574998103630454, 43334070495221218, 637223312111624, 69079574138402] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3885.2.2
    · exact block3886.2.2
    · exact block3887.2.2
    · exact block3888.2.2
    · exact block3889.2.2


theorem block3883 : Check 13 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
    25229731124572959765 25438590005595245858 25649549756436126231 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([17138381216258920429, 930377760810965418, 23699592571247331, 2168723210618223, 633653586037307] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3884.1
    · exact block3890.1
    · exact block3891.1
    · exact block3892.1
    · exact block3893.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([17285560170015050650, 938005257905416442, 23780160576729663, 2136261623187665, 618971659584155] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3884.2.1
    · exact block3890.2.1
    · exact block3891.2.1
    · exact block3892.2.1
    · exact block3893.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([17434254024088529479, 945699255268168595, 23862040344357231, 2104332601866205, 604629917372243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3884.2.2
    · exact block3890.2.2
    · exact block3891.2.2
    · exact block3892.2.2
    · exact block3893.2.2


theorem block3882 : Check 14 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
    33835507951046376149 34042548632339195178 34252960502850019127 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([25229731124572959765, 875656236268437288, 50263767483062518, 11520314792111407, 1596652711553289] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3883.1
    · exact block3894.1
    · exact block3895.1
    · exact block3896.1
    · exact block3897.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([25438590005595245858, 879177054875258233, 49429403285094432, 11238225567667086, 1538330670891896] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3883.2.1
    · exact block3894.2.1
    · exact block3895.2.1
    · exact block3896.2.1
    · exact block3897.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([25649549756436126231, 882767189521893093, 48613270736499275, 10963765892662260, 1482138999848327] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3883.2.2
    · exact block3894.2.2
    · exact block3895.2.2
    · exact block3896.2.2
    · exact block3897.2.2


theorem block3881 : Check 15 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
    49851180255666495221 49802731870811907914 49765313337814397527 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([33835507951046376149, 1326768496544045343, 187764950047495073, 26865287651912557, 2217270391667047] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3882.1
    · exact block3898.1
    · exact block3899.1
    · exact block3900.1
    · exact block3901.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([34042548632339195178, 1312407025606915443, 183117848271652449, 26004511905245243, 2122143383117665] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3882.2.1
    · exact block3898.2.1
    · exact block3899.2.1
    · exact block3900.2.1
    · exact block3901.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([34252960502850019127, 1298480679448026264, 178602765100966914, 25173233612246512, 2031097585317123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3882.2.2
    · exact block3898.2.2
    · exact block3899.2.2
    · exact block3900.2.2
    · exact block3901.2.2


theorem block3880 : Check 16 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
    87429255177423771117 86465024075015018210 85539655785815883063 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([49851180255666495221, 3257960563286413336, 428249926915704009, 37786995412737411, 1700519767592240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3881.1
    · exact block3902.1
    · exact block3903.1
    · exact block3904.1
    · exact block3905.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([49802731870811907914, 3185435944598426093, 416035560971862298, 36492747867238342, 1636453271211216] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3881.2.1
    · exact block3902.2.1
    · exact block3903.2.1
    · exact block3904.2.1
    · exact block3905.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 20 2 start))
      (fun i => ([49765313337814397527, 3115037161028088282, 404209375713598180, 35244479228821138, 1574800458009159] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3881.2.2
    · exact block3902.2.2
    · exact block3903.2.2
    · exact block3904.2.2
    · exact block3905.2.2


theorem block3780 : Check 17 5 (many cos48 48 20 2 start)
    4424551047229858387720 4419541693460920232422 4415940887109831450876 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 20 2 start)
      (fun i => ([3214564476406899495758, 87429255177423771117, 7031850742962715959, 647263196196411075, 32851979936720669, 336726236312591] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3781.1
    · exact block3880.1
    · exact block3906.1
    · exact block3907.1
    · exact block3908.1
    · exact block3909.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 20 2 start)
      (fun i => ([3228085451536401616866, 86465024075015018210, 6848626582439933318, 628755370665814659, 31873944525190153, 331020671584868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3781.2.1
    · exact block3880.2.1
    · exact block3906.2.1
    · exact block3907.2.1
    · exact block3908.2.1
    · exact block3909.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 20 2 start)
      (fun i => ([3242356911585778432366, 85539655785815883063, 6670937084551955769, 610818489345328666, 30925524489081542, 325411783223140] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3781.2.2
    · exact block3880.2.2
    · exact block3906.2.2
    · exact block3907.2.2
    · exact block3908.2.2
    · exact block3909.2.2


theorem block3915 : Check 12 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
    13791111428395593469 13895501200557417948 14000841413862210470 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([7912863749539724421, 646019084816532386, 29000244611591931, 378735737325093, 123099128187540] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3916.1
    · exact block3917.1
    · exact block3918.1
    · exact block3919.1
    · exact block3920.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([7970097264976033020, 651281770752790369, 29211617931604341, 378799987481737, 121833725071388] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3916.2.1
    · exact block3917.2.1
    · exact block3918.2.1
    · exact block3919.2.1
    · exact block3920.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([8027882994926383046, 656589444508196854, 29424567508326802, 378873168588081, 120581329724422] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3916.2.2
    · exact block3917.2.2
    · exact block3918.2.2
    · exact block3919.2.2
    · exact block3920.2.2


theorem block3914 : Check 13 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
    19723048665566832197 19861740089208911172 20001734355872928846 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([13791111428395593469, 674485881751593737, 17678583250826472, 3120431988349609, 744397594466626] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3915.1
    · exact block3921.1
    · exact block3922.1
    · exact block3923.1
    · exact block3924.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([13895501200557417948, 679094571978926119, 17650675678527534, 3070454766739813, 725721499984340] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3915.2.1
    · exact block3921.2.1
    · exact block3922.2.1
    · exact block3923.2.1
    · exact block3924.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([14000841413862210470, 683738740231746240, 17624124126196805, 3021369301446391, 707513967608789] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3915.2.2
    · exact block3921.2.2
    · exact block3922.2.2
    · exact block3923.2.2
    · exact block3924.2.2


theorem block3913 : Check 14 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
    27069277031036819205 27169873432494070204 27273257588197837022 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([19723048665566832197, 673340631706414539, 62665048492296013, 13407845061552248, 1655694127118403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3914.1
    · exact block3925.1
    · exact block3926.1
    · exact block3927.1
    · exact block3928.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([19861740089208911172, 673522651473308103, 61510416336348706, 13068627670546543, 1594128373052243] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3914.2.1
    · exact block3925.2.1
    · exact block3926.2.1
    · exact block3927.2.1
    · exact block3928.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([20001734355872928846, 673771550640898991, 60381294563316605, 12738816479572107, 1534851895738144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3914.2.2
    · exact block3925.2.2
    · exact block3926.2.2
    · exact block3927.2.2
    · exact block3928.2.2


theorem block3912 : Check 15 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
    44090234782315311397 43866364124107503828 43654323527123246358 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([27069277031036819205, 1358007108213330044, 217819159680994656, 27999351529259683, 2078862768229390] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3913.1
    · exact block3929.1
    · exact block3930.1
    · exact block3931.1
    · exact block3932.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([27169873432494070204, 1337396989472464204, 212421135922951733, 27104013635621482, 1992442333936936] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3913.2.1
    · exact block3929.2.1
    · exact block3930.2.1
    · exact block3931.2.1
    · exact block3932.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([27273257588197837022, 1317329990012765397, 207175955141554358, 26239039489675923, 1909614484772002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3913.2.2
    · exact block3929.2.2
    · exact block3930.2.2
    · exact block3931.2.2
    · exact block3932.2.2


theorem block3911 : Check 16 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
    84959663932601803501 83725789284855268636 82533348593467524614 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([44090234782315311397, 3601001042701605541, 453913521219821096, 35813713143973261, 1341092424424820] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3912.1
    · exact block3933.1
    · exact block3934.1
    · exact block3935.1
    · exact block3936.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([43866364124107503828, 3517487224956044168, 441266125266876067, 34637572631853883, 1296126904691350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3912.2.1
    · exact block3933.2.1
    · exact block3934.2.1
    · exact block3935.2.1
    · exact block3936.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([43654323527123246358, 3436342421400207860, 429008530953149504, 33501195240876394, 1252669034936417] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3912.2.2
    · exact block3933.2.2
    · exact block3934.2.2
    · exact block3935.2.2
    · exact block3936.2.2


theorem block3910 : Check 17 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
    160914842789606146277 157716212981854271212 154615984698283725878 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([84959663932601803501, 7488558604415306238, 632238598951345287, 27234078423645868, 93321080808638] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3911.1
    · exact block3937.1
    · exact block3938.1
    · exact block3939.1
    · exact block3940.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([83725789284855268636, 7297500456825223642, 615047298959203788, 26493909467381410, 92485276257338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3911.2.1
    · exact block3937.2.1
    · exact block3938.2.1
    · exact block3939.2.1
    · exact block3940.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 20 2 start))
      (fun i => ([82533348593467524614, 7111979581793464023, 598356633430614811, 25774179275499552, 91656957359247] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3911.2.2
    · exact block3937.2.2
    · exact block3938.2.2
    · exact block3939.2.2
    · exact block3940.2.2


theorem block3779 : Check 18 5 (many cos48 48 20 2 start)
    6551904442054776792402 6502073847447668686862 6454985140318411539200 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 20 2 start)
      (fun i => ([4424551047229858387720, 160914842789606146277, 11704677914805078535, 612920122771694677, 11744253537829643, 1396882246620466] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3780.1
    · exact block3910.1
    · exact block3941.1
    · exact block3942.1
    · exact block3943.1
    · exact block3944.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 20 2 start)
      (fun i => ([4419541693460920232422, 157716212981854271212, 11412966370820136720, 598480105892660668, 11583467348889727, 1446358627382560] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3780.2.1
    · exact block3910.2.1
    · exact block3941.2.1
    · exact block3942.2.1
    · exact block3943.2.1
    · exact block3944.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 20 2 start)
      (fun i => ([4415940887109831450876, 154615984698283725878, 11129260260195939141, 584399197886119143, 11426714869913191, 1497587419458662] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3780.2.2
    · exact block3910.2.2
    · exact block3941.2.2
    · exact block3942.2.2
    · exact block3943.2.2
    · exact block3944.2.2


theorem block3951 : Check 12 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    11055804149921425047 11129120023861375916 11203033555863957695 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([6576761591089903151, 498865358663555349, 19753046436033748, 353325322558298, 171260296025226] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3952.1
    · exact block3953.1
    · exact block3954.1
    · exact block3955.1
    · exact block3956.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([6618890297669678732, 502418670520479157, 19871902811848299, 351491346558434, 169185715852179] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3952.2.1
    · exact block3953.2.1
    · exact block3954.2.1
    · exact block3955.2.1
    · exact block3956.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([6661385360109580879, 505998520264700616, 19991512267719176, 349673717194193, 167136266331093] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3952.2.2
    · exact block3953.2.2
    · exact block3954.2.2
    · exact block3955.2.2
    · exact block3956.2.2


theorem block3950 : Check 13 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    15509597578266989735 15599767444130207220 15690786999192586335 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([11055804149921425047, 491523982915952502, 15909490337376028, 3961155426648875, 813551454259750] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3951.1
    · exact block3957.1
    · exact block3958.1
    · exact block3959.1
    · exact block3960.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([11129120023861375916, 494244409564952428, 15807275295058813, 3895060204114906, 792225633507711] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3951.2.1
    · exact block3957.2.1
    · exact block3958.2.1
    · exact block3959.2.1
    · exact block3960.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([11203033555863957695, 496984720379158980, 15706915402583626, 3830199041469449, 771458831645463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3951.2.2
    · exact block3957.2.2
    · exact block3958.2.2
    · exact block3959.2.2
    · exact block3960.2.2


theorem block3949 : Check 14 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    22268824525190631175 22295966857450071124 22325675645099784535 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([15509597578266989735, 560376186204789529, 74362146373065207, 14541299508504878, 1637772503725259] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3950.1
    · exact block3961.1
    · exact block3962.1
    · exact block3963.1
    · exact block3964.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([15599767444130207220, 558329504620705514, 72954641399162372, 14169275752762558, 1577197417870063] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3950.2.1
    · exact block3961.2.1
    · exact block3962.2.1
    · exact block3963.2.1
    · exact block3964.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([15690786999192586335, 556357827494191955, 71578366385150232, 13807607133129495, 1518862778119572] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3950.2.2
    · exact block3961.2.2
    · exact block3962.2.2
    · exact block3963.2.2
    · exact block3964.2.2


theorem block3948 : Check 15 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    40276363387518595103 39937454640566039604 39610843588661894599 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([22268824525190631175, 1427146850573572773, 236420324947434462, 27703287484064371, 1860691219430924] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3949.1
    · exact block3965.1
    · exact block3966.1
    · exact block3967.1
    · exact block3968.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([22295966857450071124, 1402300006769404750, 230654473911513434, 26836922112210146, 1787427968355212] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3949.2.1
    · exact block3965.2.1
    · exact block3966.2.1
    · exact block3967.2.1
    · exact block3968.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([22325675645099784535, 1378069837423159040, 225048573493340562, 25999084060480637, 1717049400080242] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3949.2.2
    · exact block3965.2.2
    · exact block3966.2.2
    · exact block3967.2.2
    · exact block3968.2.2


theorem block3947 : Check 16 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    82847398547506930735 81478440122322530628 80150625745284046775 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([40276363387518595103, 3826310858996602474, 454735159539525536, 32232551796874805, 966425097931826] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3948.1
    · exact block3969.1
    · exact block3970.1
    · exact block3971.1
    · exact block3972.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([39937454640566039604, 3738099285759125492, 442562248881171240, 31239864638740785, 938847130979513] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3948.2.1
    · exact block3969.2.1
    · exact block3970.2.1
    · exact block3971.2.1
    · exact block3972.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([39610843588661894599, 3652293523329627397, 430747099194924691, 30278459100534626, 912056130614524] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3948.2.2
    · exact block3969.2.2
    · exact block3970.2.2
    · exact block3971.2.2
    · exact block3972.2.2


theorem block3946 : Check 17 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    158204330489621480503 154981551982578952332 151850582163421833279 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([82847398547506930735, 7581910082240886800, 584548006720407037, 21015586988261939, 21204581527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3947.1
    · exact block3973.1
    · exact block3974.1
    · exact block3975.1
    · exact block3976.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([81478440122322530628, 7396736892562104381, 569709075320754782, 20506205401065462, 21201711069] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3947.2.1
    · exact block3973.2.1
    · exact block3974.2.1
    · exact block3975.2.1
    · exact block3976.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([80150625745284046775, 7216643797522518092, 555271085452963767, 20009363997032980, 21198841000] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3947.2.2
    · exact block3973.2.2
    · exact block3974.2.2
    · exact block3975.2.2
    · exact block3976.2.2


theorem block3945 : Check 18 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
    260625837593012964007 255048911260715685692 249623664939222989767 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([158204330489621480503, 11201122537496311916, 518684827647269216, 10032971680161963, 2689740382584011] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3946.1
    · exact block3977.1
    · exact block3978.1
    · exact block3979.1
    · exact block3980.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([154981551982578952332, 10939411961716234604, 507699211994812708, 10066161654653435, 2822832723902601] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3946.2.1
    · exact block3977.2.1
    · exact block3978.2.1
    · exact block3979.2.1
    · exact block3980.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 20 2 start))
      (fun i => ([151850582163421833279, 10684403095845026581, 496963199536055188, 10104407794707292, 2962510671561624] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3946.2.2
    · exact block3977.2.2
    · exact block3978.2.2
    · exact block3979.2.2
    · exact block3980.2.2


theorem block3778 : Check 19 5 (many cos48 48 20 2 start)
    9727379989696779266320 9611655064166798411854 9500537930843269647038 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 20 2 start)
      (fun i => ([6551904442054776792402, 260625837593012964007, 13208365574162440157, 450640776071354914, 54204880371517559, 15465507185794679] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3779.1
    · exact block3945.1
    · exact block3981.1
    · exact block3982.1
    · exact block3983.1
    · exact block3984.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 20 2 start)
      (fun i => ([6502073847447668686862, 255048911260715685692, 12941828556826873697, 452339072861553471, 58452571632149853, 17363446231301696] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3779.2.1
    · exact block3945.2.1
    · exact block3981.2.1
    · exact block3982.2.1
    · exact block3983.2.1
    · exact block3984.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 20 2 start)
      (fun i => ([6454985140318411539200, 249623664939222989767, 12682032195174823399, 454572989686677964, 63064956151933932, 19494301829572579] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3779.2.2
    · exact block3945.2.2
    · exact block3981.2.2
    · exact block3982.2.2
    · exact block3983.2.2
    · exact block3984.2.2


theorem block3992 : Check 12 4 (many cos48 48 20 3 start)
    9048523554068517479 9101444290628485901 9154759734590512768 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 3 start)
      (fun i => ([5551964547377036431, 392853021801353647, 14028051082735164, 429680319725479, 206989753987038] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3993.1
    · exact block3994.1
    · exact block3995.1
    · exact block3996.1
    · exact block3997.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 3 start)
      (fun i => ([5583524385320149997, 395334534131548261, 14097211216677853, 426337669734200, 204234851511684] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3993.2.1
    · exact block3994.2.1
    · exact block3995.2.1
    · exact block3996.2.1
    · exact block3997.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 3 start)
      (fun i => ([5615336380840493680, 397832493834401218, 14166764200453572, 423024888226237, 201516615042752] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3993.2.2
    · exact block3994.2.2
    · exact block3995.2.2
    · exact block3996.2.2
    · exact block3997.2.2


theorem block3991 : Check 13 4 (many cos48 48 20 3 start)
    12579910059800199879 12639258985001869749 12699219310968468592 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 3 start)
      (fun i => ([9048523554068517479, 372851545273788647, 16223413496155487, 4554317045084717, 842129636933162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3992.1
    · exact block3998.1
    · exact block3999.1
    · exact block4000.1
    · exact block4001.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 3 start)
      (fun i => ([9101444290628485901, 374469469212102819, 16070336249935858, 4476751956454223, 819675504472848] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3992.2.1
    · exact block3998.2.1
    · exact block3999.2.1
    · exact block4000.2.1
    · exact block4001.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 3 start)
      (fun i => ([9154759734590512768, 376100170948467041, 15919661266785393, 4400663035600154, 797820078010321] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3992.2.2
    · exact block3998.2.2
    · exact block3999.2.2
    · exact block4000.2.2
    · exact block4001.2.2


theorem block3990 : Check 14 4 (many cos48 48 20 3 start)
    19101295683249661311 19082841791785096677 19066856574539677440 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 3 start)
      (fun i => ([12579910059800199879, 504416755447340778, 82634472238006143, 14931473514649151, 1563568355613434] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3991.1
    · exact block4002.1
    · exact block4003.1
    · exact block4004.1
    · exact block4005.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 3 start)
      (fun i => ([12639258985001869749, 500998627951057416, 81075739422940192, 14551981813702237, 1507038686608213] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3991.2.1
    · exact block4002.2.1
    · exact block4003.2.1
    · exact block4004.2.1
    · exact block4005.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 3 start)
      (fun i => ([12699219310968468592, 497664064794592632, 79551269085559906, 14182920070585617, 1452552806393144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3991.2.2
    · exact block4002.2.2
    · exact block4003.2.2
    · exact block4004.2.2
    · exact block4005.2.2


theorem block3989 : Check 15 4 (many cos48 48 20 3 start)
    37657094516618535263 37258594188639488037 36872233868559478384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 3 start)
      (fun i => ([19101295683249661311, 1482577078425688396, 242775667267424824, 26338735282080666, 1607916407411856] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3990.1
    · exact block4006.1
    · exact block4007.1
    · exact block4008.1
    · exact block4009.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 3 start)
      (fun i => ([19082841791785096677, 1455626690700158929, 237020622972968347, 25545632505036909, 1548979983793657] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3990.2.1
    · exact block4006.2.1
    · exact block4007.2.1
    · exact block4008.2.1
    · exact block4009.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 3 start)
      (fun i => ([19066856574539677440, 1429317567919230906, 231420028343693480, 24777525295263592, 1492203810554702] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3990.2.2
    · exact block4006.2.2
    · exact block4007.2.2
    · exact block4008.2.2
    · exact block4009.2.2


theorem block3988 : Check 16 4 (many cos48 48 20 3 start)
    80169456354938100327 78783089506338552989 77435087178578867808 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 3 start)
      (fun i => ([37657094516618535263, 3894537852320112984, 435576037247579753, 27877469103322050, 634694656902595] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3989.1
    · exact block4010.1
    · exact block4011.1
    · exact block4012.1
    · exact block4013.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 3 start)
      (fun i => ([37258594188639488037, 3807443148039585572, 424512485009227793, 27085339574137758, 619976674281568] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3989.2.1
    · exact block4010.2.1
    · exact block4011.2.1
    · exact block4012.2.1
    · exact block4013.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 3 start)
      (fun i => ([36872233868559478384, 3722614899485461056, 413755337351153350, 26316138059336760, 605599988077766] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3989.2.2
    · exact block4010.2.2
    · exact block4011.2.2
    · exact block4012.2.2
    · exact block4013.2.2


theorem block3987 : Check 17 4 (many cos48 48 20 3 start)
    151860144518979728607 148816910896439041829 145854356157889683648 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 3 start)
      (fun i => ([80169456354938100327, 7346089960443452506, 517881738182258849, 15355709760588666, 89003236309909] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3988.1
    · exact block4014.1
    · exact block4015.1
    · exact block4016.1
    · exact block4017.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 3 start)
      (fun i => ([78783089506338552989, 7176640580599832284, 505763191159876577, 15029485579260660, 89788683028225] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3988.2.1
    · exact block4014.2.1
    · exact block4015.2.1
    · exact block4016.2.1
    · exact block4017.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 3 start)
      (fun i => ([77435087178578867808, 7011551171922644291, 493945052166139159, 14710282967570829, 90581061253448] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3988.2.2
    · exact block4014.2.2
    · exact block4015.2.2
    · exact block4016.2.2
    · exact block4017.2.2


theorem block3986 : Check 18 4 (many cos48 48 20 3 start)
    244712216520824047687 239718200589128868373 234851791430534017336 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 3 start)
      (fun i => ([151860144518979728607, 10279286958919807087, 424158101875965798, 11505057126068418, 4363753589280866] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3987.1
    · exact block4018.1
    · exact block4019.1
    · exact block4020.1
    · exact block4021.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 3 start)
      (fun i => ([148816910896439041829, 10056771559633883726, 416457116845922326, 11809272554644596, 4640605597999615] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3987.2.1
    · exact block4018.2.1
    · exact block4019.2.1
    · exact block4020.2.1
    · exact block4021.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 3 start)
      (fun i => ([145854356157889683648, 9839528992026404223, 408922933989909084, 12127892730941569, 4935022080321980] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3987.2.2
    · exact block4018.2.2
    · exact block4019.2.2
    · exact block4020.2.2
    · exact block4021.2.2


theorem block3985 : Check 19 4 (many cos48 48 20 3 start)
    352196143415600285551 346167649892660840301 340369963261357539344 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 3 start)
      (fun i => ([244712216520824047687, 11707278341927783824, 452634422462142517, 82179840015082275, 20794946236244629] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3986.1
    · exact block4022.1
    · exact block4023.1
    · exact block4024.1
    · exact block4025.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 3 start)
      (fun i => ([239718200589128868373, 11509355004837543330, 463557579157583715, 89647578681466149, 23781552952668710] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3986.2.1
    · exact block4022.2.1
    · exact block4023.2.1
    · exact block4024.2.1
    · exact block4025.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 3 start)
      (fun i => ([234851791430534017336, 11317174034424081336, 475578545917142337, 97866900982681109, 27197101373353734] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block3986.2.2
    · exact block4022.2.2
    · exact block4023.2.2
    · exact block4024.2.2
    · exact block4025.2.2


theorem block5 : Check 20 7 start
    316320296889627699599376612 537479520821828076737287408 1562291335988126152637810358 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 7 start
      (fun i => ([303725583201531297498773862, 833525748232980521902141, 9727379989696779266320, 352196143415600285551, 15116906904690770790, 1513498624367888073, 331435559061972865, 57433368089370130] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block6.1
    · exact block2943.1
    · exact block3778.1
    · exact block3985.1
    · exact block4026.1
    · exact block4027.1
    · exact block4028.1
    · exact block4029.1
  · refine merge cos48 48 (charge 2240 4 2) 19 7 start
      (fun i => ([524288274164438545823835490, 876932273541235737000769, 9611655064166798411854, 346167649892660840301, 15332104902673820717, 1669536973138924800, 383409134356673753, 71762254968801974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block6.2.1
    · exact block2943.2.1
    · exact block3778.2.1
    · exact block3985.2.1
    · exact block4026.2.1
    · exact block4027.2.1
    · exact block4028.2.1
    · exact block4029.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 7 start
      (fun i => ([1548374758249803078620790290, 929503326154832767407466, 9500537930843269647038, 340369963261357539344, 15590934979155311914, 1846428408116041431, 444632863646895031, 89666014888659849] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block6.2.2
    · exact block2943.2.2
    · exact block3778.2.2
    · exact block3985.2.2
    · exact block4026.2.2
    · exact block4027.2.2
    · exact block4028.2.2
    · exact block4029.2.2


theorem block4042 : Check 8 6 (many cos48 48 21 1 start)
    217407734083974042666041 253647994179345079735589 297275672867100081405838 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 7 6 (many cos48 48 21 1 start)
      (fun i => ([177138323240874762881865, 3138909790523115703858, 38089654112869313874, 1620204137078926663, 224778493886563600, 20079772932602198, 1238955957333646] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4043.1
    · exact block4044.1
    · exact block4045.1
    · exact block4046.1
    · exact block4047.1
    · exact block4048.1
    · exact block4049.1
  · refine merge cos48 48 (charge 2240 4 2) 7 6 (many cos48 48 21 1 start)
      (fun i => ([209526957364996679133957, 3453741616599289182928, 39455230418592909672, 1579475822361314419, 217936715295147102, 19405784803829295, 1199001724609219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4043.2.1
    · exact block4044.2.1
    · exact block4045.2.1
    · exact block4046.2.1
    · exact block4047.2.1
    · exact block4048.2.1
    · exact block4049.2.1
  · refine merge cos48 48 (charge 2240 4 3) 7 6 (many cos48 48 21 1 start)
      (fun i => ([248852107368561220836602, 3805674967150306989217, 40911483039510114762, 1539924178067590931, 211308026177348135, 18754448388033934, 1160335948268691] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4043.2.2
    · exact block4044.2.2
    · exact block4045.2.2
    · exact block4046.2.2
    · exact block4047.2.2
    · exact block4048.2.2
    · exact block4049.2.2


theorem block4041 : Check 9 6 (many cos48 48 21 1 start)
    250867907794936103063993 289280006314979451525749 335313402687636426482010 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 6 (many cos48 48 21 1 start)
      (fun i => ([217407734083974042666041, 2506970161847280586411, 44856209584661399837, 3870731944916461054, 265570164107710977, 10898570172099388, 198713585654456] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4042.1
    · exact block4050.1
    · exact block4051.1
    · exact block4052.1
    · exact block4053.1
    · exact block4054.1
    · exact block4055.1
  · refine merge cos48 48 (charge 2240 4 2) 8 6 (many cos48 48 21 1 start)
      (fun i => ([253647994179345079735589, 2692677744519788741434, 44230472477437452566, 3762786043484809424, 258124212293713121, 10639182506341383, 196121896586509] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4042.2.1
    · exact block4050.2.1
    · exact block4051.2.1
    · exact block4052.2.1
    · exact block4053.2.1
    · exact block4054.2.1
    · exact block4055.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 6 (many cos48 48 21 1 start)
      (fun i => ([297275672867100081405838, 2897637392704117218718, 43643234007717021587, 3657921661950300363, 250887896951071215, 10386033057414371, 193564009194491] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4042.2.2
    · exact block4050.2.2
    · exact block4051.2.2
    · exact block4052.2.2
    · exact block4053.2.2
    · exact block4054.2.2
    · exact block4055.2.2


theorem block4056 : Check 9 5 (many cos48 48 10 1 (many cos48 48 21 1 start))
    2385181256941379724076 2476775559006657317110 2578628368052139295307 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 10 1 (many cos48 48 21 1 start))
      (fun i => ([1786065769715447374680, 43046356243334537642, 3742179829874500032, 228935696523661943, 8086005863992984, 93606456080548] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4057.1
    · exact block4058.1
    · exact block4059.1
    · exact block4060.1
    · exact block4061.1
    · exact block4062.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 10 1 (many cos48 48 21 1 start))
      (fun i => ([1890636045397712074740, 42199061993887171753, 3641899557816462317, 222956697623421103, 7917587616063215, 92766820508960] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4057.2.1
    · exact block4058.2.1
    · exact block4059.2.1
    · exact block4060.2.1
    · exact block4061.2.1
    · exact block4062.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 10 1 (many cos48 48 21 1 start))
      (fun i => ([2005033193779258327485, 41382696599253273543, 3544356941884187779, 217134625648851658, 7752733026871427, 91934716339826] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4057.2.2
    · exact block4058.2.2
    · exact block4059.2.2
    · exact block4060.2.2
    · exact block4061.2.2
    · exact block4062.2.2


theorem block4040 : Check 10 6 (many cos48 48 21 1 start)
    284688931597651826675801 324077815456140599751769 371214395781093090908158 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 6 (many cos48 48 21 1 start)
      (fun i => ([250867907794936103063993, 2385181256941379724076, 75067477082211526848, 4154214824759698889, 124608346117073353, 1097939013111053, 139299473571295] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4041.1
    · exact block4056.1
    · exact block4063.1
    · exact block4064.1
    · exact block4065.1
    · exact block4066.1
    · exact block4067.1
  · refine merge cos48 48 (charge 2240 4 2) 9 6 (many cos48 48 21 1 start)
      (fun i => ([289280006314979451525749, 2476775559006657317110, 73298070171457044097, 4056617468328028685, 122254285217793020, 1090550560549055, 140839085272530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4041.2.1
    · exact block4056.2.1
    · exact block4063.2.1
    · exact block4064.2.1
    · exact block4065.2.1
    · exact block4066.2.1
    · exact block4067.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 6 (many cos48 48 21 1 start)
      (fun i => ([335313402687636426482010, 2578628368052139295307, 71577216082852456488, 3961347446743396510, 119945934388840352, 1083243759954651, 142395713579283] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4041.2.2
    · exact block4056.2.2
    · exact block4063.2.2
    · exact block4064.2.2
    · exact block4065.2.2
    · exact block4066.2.2
    · exact block4067.2.2


theorem block4069 : Check 9 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
    1877223221445995997802 1923791587275101329039 1975897664655512867103 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
      (fun i => ([1318885972734689212322, 40727902003814663844, 3394317060002673238, 185569889895592523, 5488716676674836, 26804602244650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4070.1
    · exact block4071.1
    · exact block4072.1
    · exact block4073.1
    · exact block4074.1
    · exact block4075.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
      (fun i => ([1377996765143608350751, 39851161843537847800, 3308925747998683442, 181174336719544733, 5392165212672916, 26675674679709] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4070.2.1
    · exact block4071.2.1
    · exact block4072.2.1
    · exact block4073.2.1
    · exact block4074.2.1
    · exact block4075.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
      (fun i => ([1442293367369213315703, 39000035456931657568, 3225715312557583057, 176883658568575335, 5297350168022739, 26547367243985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4070.2.2
    · exact block4071.2.2
    · exact block4072.2.2
    · exact block4073.2.2
    · exact block4074.2.2
    · exact block4075.2.2


theorem block4068 : Check 10 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
    2704177263846123000134 2732107782113535896209 2766029346489686234305 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
      (fun i => ([1877223221445995997802, 68287926391613666014, 3428553251312237176, 85816936047609186, 743866200572705, 243257863946996] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4069.1
    · exact block4076.1
    · exact block4077.1
    · exact block4078.1
    · exact block4079.1
    · exact block4080.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
      (fun i => ([1923791587275101329039, 66730243315852919553, 3354818485074452425, 84417929684375593, 746121944315742, 246817082248995] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4069.2.1
    · exact block4076.2.1
    · exact block4077.2.1
    · exact block4078.2.1
    · exact block4079.2.1
    · exact block4080.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 11 1 (many cos48 48 21 1 start))
      (fun i => ([1975897664655512867103, 65211256090596676029, 3282695442523405214, 83042691252460081, 748427737571926, 250428377119931] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4069.2.2
    · exact block4076.2.2
    · exact block4077.2.2
    · exact block4078.2.2
    · exact block4079.2.2
    · exact block4080.2.2


theorem block4039 : Check 11 6 (many cos48 48 21 1 start)
    322568905660523490120797 362181426965162989399505 409615968157303094176658 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 6 (many cos48 48 21 1 start)
      (fun i => ([284688931597651826675801, 2704177263846123000134, 84127253822230511013, 2324893477061077470, 37553777194533863, 6034741239950071, 892722028528854] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4040.1
    · exact block4068.1
    · exact block4081.1
    · exact block4082.1
    · exact block4083.1
    · exact block4084.1
    · exact block4085.1
  · refine merge cos48 48 (charge 2240 4 2) 10 6 (many cos48 48 21 1 start)
      (fun i => ([324077815456140599751769, 2732107782113535896209, 82368731639546416453, 2286864399529304341, 37731264437351242, 6154539427384041, 917911366612149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4040.2.1
    · exact block4068.2.1
    · exact block4081.2.1
    · exact block4082.2.1
    · exact block4083.2.1
    · exact block4084.2.1
    · exact block4085.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 6 (many cos48 48 21 1 start)
      (fun i => ([371214395781093090908158, 2766029346489686234305, 80648859090868339974, 2249520387644993216, 37915990286889566, 6276923210803035, 943811455335395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4040.2.2
    · exact block4068.2.2
    · exact block4081.2.2
    · exact block4082.2.2
    · exact block4083.2.2
    · exact block4084.2.2
    · exact block4085.2.2


theorem block4088 : Check 9 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
    1511086849478823922920 1534327717747247662494 1560720115450361879447 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([1010861059605704270194, 37201356350120725703, 2913905089209094940, 142308807241111255, 3391145092118998, 831777818058] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4089.1
    · exact block4090.1
    · exact block4091.1
    · exact block4092.1
    · exact block4093.1
    · exact block4094.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([1044981402940258309924, 36407276605995773073, 2846509287427028768, 139321958882813556, 3342424312840221, 831071817780] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4089.2.1
    · exact block4090.2.1
    · exact block4091.2.1
    · exact block4092.2.1
    · exact block4093.2.1
    · exact block4094.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([1081982254559181751589, 35633469845492488733, 2780692586955299060, 136398481827127147, 3294423001847132, 830366416744] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4089.2.2
    · exact block4090.2.2
    · exact block4091.2.2
    · exact block4092.2.2
    · exact block4093.2.2
    · exact block4094.2.2


theorem block4087 : Check 10 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
    2214675098856877779556 2223190028663635802406 2235182203801029779537 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([1511086849478823922920, 59204645757591919026, 2675973638502909913, 55196685169735697, 947128968568635, 354410342310103] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4088.1
    · exact block4095.1
    · exact block4096.1
    · exact block4097.1
    · exact block4098.1
    · exact block4099.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([1534327717747247662494, 57944134753675979132, 2624404693954337986, 54457862423727248, 957561288778830, 360678889198216] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4088.2.1
    · exact block4095.2.1
    · exact block4096.2.1
    · exact block4097.2.1
    · exact block4098.2.1
    · exact block4099.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([1560720115450361879447, 56712055126728374165, 2573848727782567315, 53729900180212845, 968126147010448, 367058309487575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4088.2.2
    · exact block4095.2.2
    · exact block4096.2.2
    · exact block4097.2.2
    · exact block4098.2.2
    · exact block4099.2.2


theorem block4086 : Check 11 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
    2974163894698348697938 2968697372136579461636 2966987336280775167407 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([2214675098856877779556, 68841577107470187795, 1679680880397765742, 40341114163621438, 7841324583361106, 974826596868976] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4087.1
    · exact block4100.1
    · exact block4101.1
    · exact block4102.1
    · exact block4103.1
    · exact block4104.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([2223190028663635802406, 67527994126021976363, 1657180703913966090, 40842731015241554, 8008009616888586, 1003587674838775] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4087.2.1
    · exact block4100.2.1
    · exact block4101.2.1
    · exact block4102.2.1
    · exact block4103.2.1
    · exact block4104.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 12 1 (many cos48 48 21 1 start))
      (fun i => ([2235182203801029779537, 66240677932057825499, 1635065267197143346, 41355000706719947, 8178501258866797, 1033197313576860] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4087.2.2
    · exact block4100.2.2
    · exact block4101.2.2
    · exact block4102.2.2
    · exact block4103.2.2
    · exact block4104.2.2


theorem block4038 : Check 12 6 (many cos48 48 21 1 start)
    362496161413237162963573 401984784059226622615805 449341754394493310340326 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 6 (many cos48 48 21 1 start)
      (fun i => ([322568905660523490120797, 2974163894698348697938, 66095013535823585320, 1459528278271868649, 145514022084012448, 16032816810743257, 968961449197994] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4039.1
    · exact block4086.1
    · exact block4105.1
    · exact block4106.1
    · exact block4107.1
    · exact block4108.1
    · exact block4109.1
  · refine merge cos48 48 (charge 2240 4 2) 11 6 (many cos48 48 21 1 start)
      (fun i => ([362181426965162989399505, 2968697372136579461636, 65089192370294835389, 1467127060207553025, 148644025513121371, 16449754562527270, 997462103542257] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4039.2.1
    · exact block4086.2.1
    · exact block4105.2.1
    · exact block4106.2.1
    · exact block4107.2.1
    · exact block4108.2.1
    · exact block4109.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 6 (many cos48 48 21 1 start)
      (fun i => ([409615968157303094176658, 2966987336280775167407, 64102828784942878400, 1475117974093878356, 151847265927216934, 16877811347017518, 1026801065023222] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4039.2.2
    · exact block4086.2.2
    · exact block4105.2.2
    · exact block4106.2.2
    · exact block4107.2.2
    · exact block4108.2.2
    · exact block4109.2.2


theorem block4113 : Check 9 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
    1231039870615527806841 1242794178091690240259 1256444456981904138253 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([799479534275618837589, 32724509966190811106, 2395490739544117126, 104283499671744983, 1908321850147071, 8167952650276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4114.1
    · exact block4115.1
    · exact block4116.1
    · exact block4117.1
    · exact block4118.1
    · exact block4119.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([820001368906202982085, 32063559415307926603, 2345393632777538644, 102378474243180667, 1886621384300420, 8189722123732] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4114.2.1
    · exact block4115.2.1
    · exact block4116.2.1
    · exact block4117.2.1
    · exact block4118.2.1
    · exact block4119.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([842222921872848296713, 31417708008831013978, 2296356888334057846, 100508784164154505, 1865174808290706, 8211549617845] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4114.2.2
    · exact block4115.2.2
    · exact block4116.2.2
    · exact block4117.2.2
    · exact block4118.2.2
    · exact block4119.2.2


theorem block4112 : Check 10 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
    1806671061616189658119 1807466000601372999577 1810375822649842264007 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([1231039870615527806841, 49275762144848130955, 1999494067282805728, 34460304498452444, 1530886262050232, 453487500878079] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4113.1
    · exact block4120.1
    · exact block4121.1
    · exact block4122.1
    · exact block4123.1
    · exact block4124.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([1242794178091690240259, 48318077545726840135, 1965557657101441770, 34122789780735640, 1551441411268910, 462571031135099] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4113.2.1
    · exact block4120.2.1
    · exact block4121.2.1
    · exact block4122.2.1
    · exact block4123.2.1
    · exact block4124.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([1256444456981904138253, 47379883110579427205, 1932211513508604387, 33789895765552850, 1572294903734811, 471836508020792] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4113.2.2
    · exact block4120.2.2
    · exact block4121.2.2
    · exact block4122.2.2
    · exact block4123.2.2
    · exact block4124.2.2


theorem block4111 : Check 11 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
    2401364322486363069199 2392532896662931592639 2385993516782301768817 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([1806671061616189658119, 54190350333286674872, 1201885920227854417, 49216406520624007, 9311605406897370, 1002492937211735] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4112.1
    · exact block4125.1
    · exact block4126.1
    · exact block4127.1
    · exact block4128.1
    · exact block4129.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([1807466000601372999577, 53265696767108474955, 1190359842388640379, 50012578985498744, 9518607421306950, 1032493199492901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4112.2.1
    · exact block4125.2.1
    · exact block4126.2.1
    · exact block4127.2.1
    · exact block4128.2.1
    · exact block4129.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([1810375822649842264007, 52357729250930661889, 1179049378561704688, 50824484733757085, 9730489779038551, 1063391239407735] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4112.2.2
    · exact block4125.2.2
    · exact block4126.2.2
    · exact block4127.2.2
    · exact block4128.2.2
    · exact block4129.2.2


theorem block4110 : Check 12 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
    2984811101347486365479 2970676207743039809043 2958982203952199993015 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([2401364322486363069199, 51193973740774252984, 1419319948180387317, 167649582341786721, 16185218386803217, 858108371189960] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4111.1
    · exact block4130.1
    · exact block4131.1
    · exact block4132.1
    · exact block4133.1
    · exact block4134.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([2392532896662931592639, 50567548625525031102, 1435236251799381221, 171274504340886302, 16602443857025158, 881840532804367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4111.2.1
    · exact block4130.2.1
    · exact block4131.2.1
    · exact block4132.2.1
    · exact block4133.2.1
    · exact block4134.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 13 1 (many cos48 48 21 1 start))
      (fun i => ([2385993516782301768817, 49953480124120331379, 1451592938172465443, 174983994842097053, 17030618564423148, 906229039833644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4111.2.2
    · exact block4130.2.2
    · exact block4131.2.2
    · exact block4132.2.2
    · exact block4133.2.2
    · exact block4134.2.2


theorem block4135 : Check 12 4 (many cos48 48 13 2 (many cos48 48 21 1 start))
    56794151439496331240 56745996472137598179 56712741024929869433 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 2 (many cos48 48 21 1 start))
      (fun i => ([39742803793914026312, 1505141367053755052, 187123274184071978, 15861411051487153, 730810942934259] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4136.1
    · exact block4137.1
    · exact block4138.1
    · exact block4139.1
    · exact block4140.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 2 (many cos48 48 21 1 start))
      (fun i => ([39401025630609288891, 1528083911791653845, 191163579929193462, 16261954106023277, 749443593855661] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4136.2.1
    · exact block4137.2.1
    · exact block4138.2.1
    · exact block4139.2.1
    · exact block4140.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 2 (many cos48 48 21 1 start))
      (fun i => ([39067385051671830881, 1551549914203010147, 195297181148227978, 16672734102304705, 768551300170959] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4136.2.2
    · exact block4137.2.2
    · exact block4138.2.2
    · exact block4139.2.2
    · exact block4140.2.2


theorem block4037 : Check 13 6 (many cos48 48 21 1 start)
    402281298947476931796137 441608406758038041592021 488834290655041467985798 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 6 (many cos48 48 21 1 start)
      (fun i => ([362496161413237162963573, 2984811101347486365479, 56794151439496331240, 3078924219403910368, 269276079436842216, 12960116426471171, 199299637536201] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4038.1
    · exact block4110.1
    · exact block4135.1
    · exact block4141.1
    · exact block4142.1
    · exact block4143.1
    · exact block4144.1
  · refine merge cos48 48 (charge 2240 4 2) 12 6 (many cos48 48 21 1 start)
      (fun i => ([401984784059226622615805, 2970676207743039809043, 56745996472137598179, 3138585688089564358, 275081550651690040, 13240684012681118, 201937273667116] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4038.2.1
    · exact block4110.2.1
    · exact block4135.2.1
    · exact block4141.2.1
    · exact block4142.2.1
    · exact block4143.2.1
    · exact block4144.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 6 (many cos48 48 21 1 start)
      (fun i => ([449341754394493310340326, 2958982203952199993015, 56712741024929869433, 3199568148526036144, 281017081279301117, 13527361075193923, 204609817660609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4038.2.2
    · exact block4110.2.2
    · exact block4135.2.2
    · exact block4141.2.2
    · exact block4142.2.2
    · exact block4143.2.2
    · exact block4144.2.2


theorem block4149 : Check 9 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
    1009870521416668360141 1016250470197993732675 1023833269870524330650 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([647916029972384665601, 27942381047117121626, 1913062592106440447, 74089498828992229, 998544728665494, 35431382570080] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4150.1
    · exact block4151.1
    · exact block4152.1
    · exact block4153.1
    · exact block4154.1
    · exact block4155.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([661034017371331090115, 27421120741122824092, 1877274586981780741, 72924044011657869, 989978851897819, 35628346209905] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4150.2.1
    · exact block4151.2.1
    · exact block4152.2.1
    · exact block4153.2.1
    · exact block4154.2.1
    · exact block4155.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([675219108367006499650, 26910574295067549952, 1842164236334966373, 71777293418368674, 981489762767743, 35826404773850] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4150.2.2
    · exact block4151.2.2
    · exact block4152.2.2
    · exact block4153.2.2
    · exact block4154.2.2
    · exact block4155.2.2


theorem block4148 : Check 10 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
    1468744754619549751545 1467277025093667667301 1467153031302909306988 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1009870521416668360141, 39866678784610432562, 1455037739305566025, 22610502990007031, 2253652493778946, 525104557860832] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4149.1
    · exact block4156.1
    · exact block4157.1
    · exact block4158.1
    · exact block4159.1
    · exact block4160.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1016250470197993732675, 39168393851918367193, 1433566598136294621, 22498737165591274, 2286095973902950, 536431246216873] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4149.2.1
    · exact block4156.2.1
    · exact block4157.2.1
    · exact block4158.2.1
    · exact block4159.2.1
    · exact block4160.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1023833269870524330650, 38482861060691142073, 1412423861061275573, 22389202510009945, 2319051375696092, 548002255189054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4149.2.2
    · exact block4156.2.2
    · exact block4157.2.2
    · exact block4158.2.2
    · exact block4159.2.2
    · exact block4160.2.2


theorem block4147 : Check 11 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
    1926976195236028089773 1919176927115911894579 1912830884217783716018 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1468744754619549751545, 41696043390739986338, 890687728576922276, 59943380857685728, 10210567401013200, 974428290802174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4148.1
    · exact block4161.1
    · exact block4162.1
    · exact block4163.1
    · exact block4164.1
    · exact block4165.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1467277025093667667301, 41070243978587321679, 886276201360516929, 60987118576679792, 10441790034543083, 1003171657890729] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4148.2.1
    · exact block4161.2.1
    · exact block4162.2.1
    · exact block4163.2.1
    · exact block4164.2.1
    · exact block4165.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1467153031302909306988, 40454634934794340155, 882001543787796747, 62051413280122674, 10678504257647460, 1032762887422715] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4148.2.2
    · exact block4161.2.2
    · exact block4162.2.2
    · exact block4163.2.2
    · exact block4164.2.2
    · exact block4165.2.2


theorem block4146 : Check 12 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
    2397903806218946280771 2387771986510465553917 2379201059573797714568 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1926976195236028089773, 39712126630926681379, 1453639725569067739, 180080422866248945, 15394080806381733, 712354908694169] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4147.1
    · exact block4166.1
    · exact block4167.1
    · exact block4168.1
    · exact block4169.1
    · exact block4170.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1919176927115911894579, 39359467057888618965, 1475047070895128973, 183912004315634010, 15777207097373189, 730283338179214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4147.2.1
    · exact block4166.2.1
    · exact block4167.2.1
    · exact block4168.2.1
    · exact block4169.2.1
    · exact block4170.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([1912830884217783716018, 39014848662934325807, 1496941660087757902, 187830826915495086, 16169986929055753, 748662987386165] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4147.2.2
    · exact block4166.2.2
    · exact block4167.2.2
    · exact block4168.2.2
    · exact block4169.2.2
    · exact block4170.2.2


theorem block4171 : Check 12 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 21 1 start)))
    49439432513125718833 49625279835751438100 49823995018527737306 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 21 1 start)))
      (fun i => ([31374508796718323553, 1613630711551781105, 194926148890388753, 14637431887247306, 578289389493911] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4172.1
    · exact block4173.1
    · exact block4174.1
    · exact block4175.1
    · exact block4176.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 21 1 start)))
      (fun i => ([31231338834903976092, 1640978502816341300, 199040730517152321, 14989789349676520, 591386669714204] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4172.2.1
    · exact block4173.2.1
    · exact block4174.2.1
    · exact block4175.2.1
    · exact block4176.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 14 1 (many cos48 48 21 1 start)))
      (fun i => ([31093942543922805938, 1668902186038980219, 203247343648541622, 15350695294621935, 604780581261798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4172.2.2
    · exact block4173.2.2
    · exact block4174.2.2
    · exact block4175.2.2
    · exact block4176.2.2


theorem block4145 : Check 13 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
    3042400705875573781637 3037039925459685146797 3033430178698832879092 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([2397903806218946280771, 49439432513125718833, 3217714365241930195, 256813307323185599, 10572964382941979, 96818100090578] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4146.1
    · exact block4171.1
    · exact block4177.1
    · exact block4178.1
    · exact block4179.1
    · exact block4180.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([2387771986510465553917, 49625279835751438100, 3279566097029838489, 262086115560455826, 10781009560117934, 97709402055360] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4146.2.1
    · exact block4171.2.1
    · exact block4177.2.1
    · exact block4178.2.1
    · exact block4179.2.1
    · exact block4180.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 14 1 (many cos48 48 21 1 start))
      (fun i => ([2379201059573797714568, 49823995018527737306, 3342722692347597679, 267470639652364430, 10993182357090835, 98608909295722] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4146.2.2
    · exact block4171.2.2
    · exact block4177.2.2
    · exact block4178.2.2
    · exact block4179.2.2
    · exact block4180.2.2


theorem block4182 : Check 12 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
    44784027565592555978 45133625484515260644 45495057733947599628 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
      (fun i => ([25628408727756361858, 1750099923320571322, 197065458583626983, 13074144568035158, 429738692965681] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4183.1
    · exact block4184.1
    · exact block4185.1
    · exact block4186.1
    · exact block4187.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
      (fun i => ([25626423839779565772, 1780743367393696333, 201100273693382316, 13369946331016151, 438115897026987] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4183.2.1
    · exact block4184.2.1
    · exact block4185.2.1
    · exact block4186.2.1
    · exact block4187.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
      (fun i => ([25629058044523169276, 1812001368427849872, 205221795194915494, 13672473589401534, 446656403925652] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4183.2.2
    · exact block4184.2.2
    · exact block4185.2.2
    · exact block4186.2.2
    · exact block4187.2.2


theorem block4181 : Check 13 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
    77253534204888415090 78213266535962397396 79197053689097660492 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
      (fun i => ([44784027565592555978, 3313013463007195040, 237618986485486991, 8190191932671491, 28569858820206] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4182.1
    · exact block4188.1
    · exact block4189.1
    · exact block4190.1
    · exact block4191.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
      (fun i => ([45133625484515260644, 3374896652429546386, 242221518499461634, 8334124658855158, 28712433770087] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4182.2.1
    · exact block4188.2.1
    · exact block4189.2.1
    · exact block4190.2.1
    · exact block4191.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 2 (many cos48 48 21 1 start))
      (fun i => ([45495057733947599628, 3438022810130878240, 246915500331254462, 8480617957166180, 28855720225631] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4182.2.2
    · exact block4188.2.2
    · exact block4189.2.2
    · exact block4190.2.2
    · exact block4191.2.2


theorem block4036 : Check 14 6 (many cos48 48 21 1 start)
    444224057999657171176269 483558650116847798035457 530814740326849014055254 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 6 (many cos48 48 21 1 start)
      (fun i => ([402281298947476931796137, 3042400705875573781637, 77253534204888415090, 4689503168587397030, 199599618486279981, 2611595199547178, 198245172583073] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4037.1
    · exact block4145.1
    · exact block4181.1
    · exact block4192.1
    · exact block4193.1
    · exact block4194.1
    · exact block4195.1
  · refine merge cos48 48 (charge 2240 4 2) 13 6 (many cos48 48 21 1 start)
      (fun i => ([441608406758038041592021, 3037039925459685146797, 78213266535962397396, 4773503115952053716, 202871459080606578, 2635885397448831, 195662621976395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4037.2.1
    · exact block4145.2.1
    · exact block4181.2.1
    · exact block4192.2.1
    · exact block4193.2.1
    · exact block4194.2.1
    · exact block4195.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 6 (many cos48 48 21 1 start)
      (fun i => ([488834290655041467985798, 3033430178698832879092, 79197053689097660492, 4859084943701036760, 206198106889992723, 2660469542741586, 193113714396425] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4037.2.2
    · exact block4145.2.2
    · exact block4181.2.2
    · exact block4192.2.2
    · exact block4193.2.2
    · exact block4194.2.2
    · exact block4195.2.2


theorem block4201 : Check 9 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
    834966241218776722992 838923999463043226327 843684554343595239659 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([535835793673312266256, 23459183139860506076, 1508330412099042573, 52015233772097610, 524743905207766, 68795272289468] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4202.1
    · exact block4203.1
    · exact block4204.1
    · exact block4205.1
    · exact block4206.1
    · exact block4207.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([544853774128670616365, 23059387026111181321, 1483184672084144200, 51312472649230407, 521898224886446, 69328748927516] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4202.2.1
    · exact block4203.2.1
    · exact block4204.2.1
    · exact block4205.2.1
    · exact block4206.2.1
    · exact block4207.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([554582637985167506861, 22667005578505299807, 1458463581033020247, 50619446511399646, 519073594298879, 69866362438839] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4202.2.2
    · exact block4203.2.2
    · exact block4204.2.2
    · exact block4205.2.2
    · exact block4206.2.2
    · exact block4207.2.2


theorem block4200 : Check 10 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
    1197159505742111354242 1195583848474423139965 1194900332941449824949 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([834966241218776722992, 31843931609399028317, 1053360193851501724, 17118574689008536, 2900872609672405, 562027855931370] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4201.1
    · exact block4208.1
    · exact block4209.1
    · exact block4210.1
    · exact block4211.1
    · exact block4212.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([838923999463043226327, 31343658747505871223, 1039969132846811370, 17132034199399420, 2944338739531189, 574574604196809] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4201.2.1
    · exact block4208.2.1
    · exact block4209.2.1
    · exact block4210.2.1
    · exact block4211.2.1
    · exact block4212.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([843684554343595239659, 30851576878905796309, 1026759007324621923, 17147139784103030, 2988518584772592, 587401446927985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4201.2.2
    · exact block4208.2.2
    · exact block4209.2.2
    · exact block4210.2.2
    · exact block4211.2.2
    · exact block4212.2.2


theorem block4199 : Check 11 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
    1551397665780091137742 1545769377884118780157 1541101736724737354981 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1197159505742111354242, 31954245685598362630, 708137652094953190, 68806442110847729, 10460768697507407, 900632297800585] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4200.1
    · exact block4213.1
    · exact block4214.1
    · exact block4215.1
    · exact block4216.1
    · exact block4217.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1195583848474423139965, 31537731921941379324, 708042087044588425, 70015105051973054, 10696015306498392, 926158744393571] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4200.2.1
    · exact block4213.2.1
    · exact block4214.2.1
    · exact block4215.2.1
    · exact block4216.2.1
    · exact block4217.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1194900332941449824949, 31127408874411165264, 708052786348091334, 71247319898821630, 10936761443985962, 952408682113021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4200.2.2
    · exact block4213.2.2
    · exact block4214.2.2
    · exact block4215.2.2
    · exact block4216.2.2
    · exact block4217.2.2


theorem block4198 : Check 12 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
    1941589923991990197710 1935522478819036509605 1930498737270345984551 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1551397665780091137742, 31481431718117778888, 1493709440065668384, 181281986277508329, 13865882998898364, 554183936937509] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4199.1
    · exact block4218.1
    · exact block4219.1
    · exact block4220.1
    · exact block4221.1
    · exact block4222.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1545769377884118780157, 31308717133053313604, 1517806674657032192, 185003231944636505, 14190963584891129, 566467991909219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4199.2.1
    · exact block4218.2.1
    · exact block4219.2.1
    · exact block4220.2.1
    · exact block4221.2.1
    · exact block4222.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1541101736724737354981, 31141599156600270489, 1542403443682373663, 188805551099467294, 14523729570199977, 579024335549890] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4199.2.2
    · exact block4218.2.2
    · exact block4219.2.2
    · exact block4220.2.2
    · exact block4221.2.2
    · exact block4222.2.2


theorem block4223 : Check 12 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
    44069043814662808877 44383422827805656265 44709052344164236414 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([25632419230552500557, 1680732789106910177, 190633430367694327, 12774570711103709, 423354979690273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4224.1
    · exact block4225.1
    · exact block4226.1
    · exact block4227.1
    · exact block4228.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([25613720668862436953, 1709648813415218602, 194486522566443106, 13060324375437646, 431545625801955] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4224.2.1
    · exact block4225.2.1
    · exact block4226.2.1
    · exact block4227.2.1
    · exact block4228.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([25599507833837679102, 1739138967976065300, 198421431611358676, 13352502877023533, 439894736292102] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4224.2.2
    · exact block4225.2.2
    · exact block4226.2.2
    · exact block4227.2.2
    · exact block4228.2.2


theorem block4197 : Check 13 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
    2529119305915343563080 2528914426039092090151 2529919636851219304363 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1941589923991990197710, 44069043814662808877, 3193124961468552315, 230887549930983020, 8025339769758458, 28566935120805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4198.1
    · exact block4223.1
    · exact block4229.1
    · exact block4230.1
    · exact block4231.1
    · exact block4232.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1935522478819036509605, 44383422827805656265, 3251983047514388185, 235303611409700461, 8164867812826187, 28709488167458] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4198.2.1
    · exact block4223.2.1
    · exact block4229.2.1
    · exact block4230.2.1
    · exact block4231.2.1
    · exact block4232.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([1930498737270345984551, 44709052344164236414, 3312009877977748865, 239806370387803679, 8306851262679244, 28852752573976] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4198.2.2
    · exact block4223.2.2
    · exact block4229.2.2
    · exact block4230.2.2
    · exact block4231.2.2
    · exact block4232.2.2


theorem block4234 : Check 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
    41147992317334275094 41571682430239762474 42005971866562410829 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([21831908069815353206, 1808431152296377581, 187160098221400675, 11005419637543581, 288702714555653] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4235.1
    · exact block4236.1
    · exact block4237.1
    · exact block4238.1
    · exact block4239.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([21912825839739080458, 1839450846305682988, 190795608247775498, 11233196923890505, 293307534006875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4235.2.1
    · exact block4236.2.1
    · exact block4237.2.1
    · exact block4238.2.1
    · exact block4239.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([21997708388208175477, 1871060275288430325, 194504621560774254, 11465705805628457, 297985800506252] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4235.2.2
    · exact block4236.2.2
    · exact block4237.2.2
    · exact block4238.2.2
    · exact block4239.2.2


theorem block4233 : Check 13 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
    72067276940087812134 73037821656439140890 74029190451785695885 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([41147992317334275094, 3221148611489062592, 206811451564897890, 5831651527995282, 502774227370] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4234.1
    · exact block4240.1
    · exact block4241.1
    · exact block4242.1
    · exact block4243.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([41571682430239762474, 3278075159244226754, 210503186680547970, 5920419444086162, 503106353495] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4234.2.1
    · exact block4240.2.1
    · exact block4241.2.1
    · exact block4242.2.1
    · exact block4243.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 15 1 (many cos48 48 21 1 start)))
      (fun i => ([42005971866562410829, 3336072333213803496, 214262247529060432, 6010560118631951, 503438699018] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4234.2.2
    · exact block4240.2.2
    · exact block4241.2.2
    · exact block4242.2.2
    · exact block4243.2.2


theorem block4196 : Check 14 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
    3434141502637651256196 3446682576405061348779 3460694551957119241933 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([2529119305915343563080, 72067276940087812134, 4289448405698962576, 157696168602372020, 1804612837175328, 357143072102528] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4197.1
    · exact block4233.1
    · exact block4244.1
    · exact block4245.1
    · exact block4246.1
    · exact block4247.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([2528914426039092090151, 73037821656439140890, 4360835108689628414, 160008335502561476, 1807917717975941, 350912385928744] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4197.2.1
    · exact block4233.2.1
    · exact block4244.2.1
    · exact block4245.2.1
    · exact block4246.2.1
    · exact block4247.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 15 1 (many cos48 48 21 1 start))
      (fun i => ([2529919636851219304363, 74029190451785695885, 4433465948704425188, 162355362121998252, 1811379716426354, 344790399750085] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4197.2.2
    · exact block4233.2.2
    · exact block4244.2.2
    · exact block4245.2.2
    · exact block4246.2.2
    · exact block4247.2.2


theorem block4250 : Check 12 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
    38454415881156679135 38910952479787262467 39376932105068364122 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([19353269990513094751, 1834327741379182992, 172482399238775694, 8881876265292424, 170396086884139] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4251.1
    · exact block4252.1
    · exact block4253.1
    · exact block4254.1
    · exact block4255.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([19487178336146849315, 1864558590241856530, 175626667278189506, 9047053850141748, 172480239029802] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4251.2.1
    · exact block4252.2.1
    · exact block4253.2.1
    · exact block4254.2.1
    · exact block4255.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([19624669190214520090, 1895332009350508206, 178830137282567088, 9215315848180089, 174589882900339] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4251.2.2
    · exact block4252.2.2
    · exact block4253.2.2
    · exact block4254.2.2
    · exact block4255.2.2


theorem block4249 : Check 13 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
    67195223328916921343 68125468145562089667 69073365916292077754 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([38454415881156679135, 3056501965051478144, 173577391315012778, 3833732869839883, 15930247077133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4250.1
    · exact block4256.1
    · exact block4257.1
    · exact block4258.1
    · exact block4259.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([38910952479787262467, 3107057117410946918, 176397924032317528, 3882956605731908, 15871145513133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4250.2.1
    · exact block4256.2.1
    · exact block4257.2.1
    · exact block4258.2.1
    · exact block4259.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([39376932105068364122, 3158495864102162118, 179265148663821228, 3932822945725989, 15812263217223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4250.2.2
    · exact block4256.2.2
    · exact block4257.2.2
    · exact block4258.2.2
    · exact block4259.2.2


theorem block4248 : Check 14 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
    100679624443810916983 102113600858001672195 103573230145014635130 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([67195223328916921343, 3818483589147768686, 119642728160353739, 1755657563493095, 557867739473586] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4249.1
    · exact block4260.1
    · exact block4261.1
    · exact block4262.1
    · exact block4263.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([68125468145562089667, 3876968827413508390, 121165986075972856, 1739585546918153, 545730612924123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4249.2.1
    · exact block4260.2.1
    · exact block4261.2.1
    · exact block4262.2.1
    · exact block4263.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 2 (many cos48 48 21 1 start))
      (fun i => ([69073365916292077754, 3936390228904653860, 122709948679513482, 1723809639234313, 533857545094057] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4249.2.2
    · exact block4260.2.2
    · exact block4261.2.2
    · exact block4262.2.2
    · exact block4263.2.2


theorem block4035 : Check 15 6 (many cos48 48 21 1 start)
    492114509415664078115137 531693683514057834580121 579213672373062573520218 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 6 (many cos48 48 21 1 start)
      (fun i => ([444224057999657171176269, 3434141502637651256196, 100679624443810916983, 3861203316195714985, 84644229291509264, 9182354193478700, 1652501562692409] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4036.1
    · exact block4196.1
    · exact block4248.1
    · exact block4264.1
    · exact block4265.1
    · exact block4266.1
    · exact block4267.1
  · refine merge cos48 48 (charge 2240 4 2) 14 6 (many cos48 48 21 1 start)
      (fun i => ([483558650116847798035457, 3446682576405061348779, 102113600858001672195, 3911907650285867070, 84590234765826670, 8946444107893798, 1591112671051350] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4036.2.1
    · exact block4196.2.1
    · exact block4248.2.1
    · exact block4264.2.1
    · exact block4265.2.1
    · exact block4266.2.1
    · exact block4267.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 6 (many cos48 48 21 1 start)
      (fun i => ([530814740326849014055254, 3460694551957119241933, 103573230145014635130, 3963367113245710243, 84554708485830885, 8717174973391405, 1532004319472702] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4036.2.2
    · exact block4196.2.2
    · exact block4248.2.2
    · exact block4264.2.2
    · exact block4265.2.2
    · exact block4266.2.2
    · exact block4267.2.2


theorem block4274 : Check 9 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    698979479114456019036 701839178221271893539 705261933338052122630 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([451830468674392299012, 19642705029118503908, 1193546584949769110, 36885661292618620, 326297479745294, 98126534337607] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4275.1
    · exact block4276.1
    · exact block4277.1
    · exact block4278.1
    · exact block4279.1
    · exact block4280.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([458489825459669519027, 19337352653263989304, 1175753764281765700, 36455421560577492, 325909763238548, 99035993330321] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4275.2.1
    · exact block4276.2.1
    · exact block4277.2.1
    · exact block4278.2.1
    · exact block4279.2.1
    · exact block4280.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([465649682896080389310, 19037138343326238252, 1158229935813712506, 36030357863782467, 325530285670003, 99953881395405] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4275.2.2
    · exact block4276.2.2
    · exact block4277.2.2
    · exact block4278.2.2
    · exact block4279.2.2
    · exact block4280.2.2


theorem block4273 : Check 10 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    986724814394008302834 985652837554665648641 985201417073409112446 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([698979479114456019036, 25521142452379222223, 775730823199470488, 15237176036923701, 3344926428272035, 565925955174474] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4274.1
    · exact block4281.1
    · exact block4282.1
    · exact block4283.1
    · exact block4284.1
    · exact block4285.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([701839178221271893539, 25160642357639016047, 767283835110739797, 15321165705855546, 3395922122860162, 578603946148316] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4274.2.1
    · exact block4281.2.1
    · exact block4282.2.1
    · exact block4283.2.1
    · exact block4284.2.1
    · exact block4285.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([705261933338052122630, 24805460121709132212, 758939564291529072, 15406858832454428, 3447764119256571, 591565952113278] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4274.2.2
    · exact block4281.2.2
    · exact block4282.2.2
    · exact block4283.2.2
    · exact block4284.2.2
    · exact block4285.2.2


theorem block4272 : Check 11 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    1266099816749192564224 1262449573483486479473 1259464726347829081170 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([986724814394008302834, 24839966078676104975, 605969994852288695, 73744833563685699, 10142585720310221, 798382237874695] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4273.1
    · exact block4286.1
    · exact block4287.1
    · exact block4288.1
    · exact block4289.1
    · exact block4290.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([985652837554665648641, 24560833420505920776, 608296420584109274, 75014791523731562, 10364151721145601, 819670025221221] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4273.2.1
    · exact block4286.2.1
    · exact block4287.2.1
    · exact block4288.2.1
    · exact block4289.2.1
    · exact block4290.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([985201417073409112446, 24285572372466927606, 610717343505601157, 76308822327456686, 10590715122525109, 841525422753212] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4273.2.2
    · exact block4286.2.2
    · exact block4287.2.2
    · exact block4288.2.2
    · exact block4289.2.2
    · exact block4290.2.2


theorem block4271 : Check 12 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    1598436810206007883236 1595404198931997464261 1593103601565743400756 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([1266099816749192564224, 25776467067703111050, 1494707231931894314, 172711923976005716, 11926459109409117, 405089239851541] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4272.1
    · exact block4291.1
    · exact block4292.1
    · exact block4293.1
    · exact block4294.1
    · exact block4295.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([1262449573483486479473, 25711980005737590050, 1519025478992442314, 176073055382547658, 12184420925285755, 412753962834959] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4272.2.1
    · exact block4291.2.1
    · exact block4292.2.1
    · exact block4293.2.1
    · exact block4294.2.1
    · exact block4295.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([1259464726347829081170, 25651679137916029073, 1543813467396812573, 179503094162274611, 12447994639504596, 420563710599668] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4272.2.2
    · exact block4291.2.2
    · exact block4292.2.2
    · exact block4293.2.2
    · exact block4294.2.2
    · exact block4295.2.2


theorem block4296 : Check 12 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
    39696653863932410931 40057759785585849647 40428454771933730745 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([21713597920740225771, 1674592131100665398, 176739057105791629, 10625246253045880, 285852734399670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4297.1
    · exact block4298.1
    · exact block4299.1
    · exact block4300.1
    · exact block4301.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([21763434642052593735, 1702552760926704488, 180097226262093963, 10841356127738267, 290389358858772] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4297.2.1
    · exact block4298.2.1
    · exact block4299.2.1
    · exact block4300.2.1
    · exact block4301.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([21816947239719777833, 1731035111133653947, 183521939948031895, 11061878646351254, 294997981794733] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4297.2.2
    · exact block4298.2.2
    · exact block4299.2.2
    · exact block4300.2.2
    · exact block4301.2.2


theorem block4270 : Check 13 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    2132186341144752352794 2135131978480703239059 2138949003799892080542 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([1598436810206007883236, 39696653863932410931, 3013548189911193275, 197318759377264023, 5694188575117773, 902086940174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4271.1
    · exact block4296.1
    · exact block4302.1
    · exact block4303.1
    · exact block4304.1
    · exact block4305.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([1595404198931997464261, 40057759785585849647, 3065656822164766591, 200768888721861902, 5779610202250688, 902885237734] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4271.2.1
    · exact block4296.2.1
    · exact block4302.2.1
    · exact block4303.2.1
    · exact block4304.2.1
    · exact block4305.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([1593103601565743400756, 40428454771933730745, 3118726537486862152, 204280717863569450, 5866333354444931, 903684241743] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4271.2.2
    · exact block4296.2.2
    · exact block4302.2.2
    · exact block4303.2.2
    · exact block4304.2.2
    · exact block4305.2.2


theorem block4307 : Check 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
    37693478472582102421 38122969115813360724 38561467059028377011 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([19191816438310180173, 1771494862538523003, 168567765011171412, 8791223750268749, 172350855439023] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4308.1
    · exact block4309.1
    · exact block4310.1
    · exact block4311.1
    · exact block4312.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([19311697259505047620, 1800402274544009628, 171614125137153882, 8953847496885133, 174471047763666] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4308.2.1
    · exact block4309.2.1
    · exact block4310.2.1
    · exact block4311.2.1
    · exact block4312.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([19435004283116857515, 1829824437341718589, 174717402706885482, 9119491720711715, 176617321859021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4308.2.2
    · exact block4309.2.2
    · exact block4310.2.2
    · exact block4311.2.2
    · exact block4312.2.2


theorem block4306 : Check 13 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
    65677259889986795941 66564174788130444076 67467964393310307347 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([37693478472582102421, 2970535894633429923, 170692512316146717, 3832782163493937, 14058469870434] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4307.1
    · exact block4313.1
    · exact block4314.1
    · exact block4315.1
    · exact block4316.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([38122969115813360724, 3019259103208516289, 173445364464187906, 3881873376018844, 14009467240018] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4307.2.1
    · exact block4313.2.1
    · exact block4314.2.1
    · exact block4315.2.1
    · exact block4316.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([38561467059028377011, 3068827429677170072, 176243466855755184, 3931603817494086, 13960635414662] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4307.2.2
    · exact block4313.2.2
    · exact block4314.2.2
    · exact block4315.2.2
    · exact block4316.2.2


theorem block4269 : Check 14 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    2947636505196665902516 2961834119035582891483 2977109482491346694316 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([2132186341144752352794, 65677259889986795941, 3726824877919892553, 118133238556603525, 1708194683569653, 539230501126061] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4270.1
    · exact block4306.1
    · exact block4317.1
    · exact block4318.1
    · exact block4319.1
    · exact block4320.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([2135131978480703239059, 66564174788130444076, 3783443808792604428, 119628543450881989, 1693382833859830, 527694346615282] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4270.2.1
    · exact block4306.2.1
    · exact block4317.2.1
    · exact block4318.2.1
    · exact block4319.2.1
    · exact block4320.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([2138949003799892080542, 67467964393310307347, 3840962046179033508, 121144004299900628, 1678845092561499, 516404993538432] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4270.2.2
    · exact block4306.2.2
    · exact block4317.2.2
    · exact block4318.2.2
    · exact block4319.2.2
    · exact block4320.2.2


theorem block4323 : Check 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
    35356321995767054046 35789412878113461036 36230351768049072405 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([17479467137741640166, 1755713342771132777, 150572705481376460, 6752765079951014, 82168859055261] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4324.1
    · exact block4325.1
    · exact block4326.1
    · exact block4327.1
    · exact block4328.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([17631192304426972348, 1782874284300946089, 153095477981915003, 6862780627895267, 82865476269460] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4324.2.1
    · exact block4325.2.1
    · exact block4326.2.1
    · exact block4327.2.1
    · exact block4328.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([17786041036689902909, 1810488352262844784, 155661651049560399, 6974600002434321, 83567999316461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4324.2.2
    · exact block4325.2.2
    · exact block4326.2.2
    · exact block4327.2.2
    · exact block4328.2.2


theorem block4322 : Check 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
    60688560188567951678 61503761888284201796 62332853639956987221 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([35356321995767054046, 2744392424125244019, 137587265850521081, 2308300167026082, 71175877600307] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4323.1
    · exact block4329.1
    · exact block4330.1
    · exact block4331.1
    · exact block4332.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([35789412878113461036, 2786086871787330934, 139579416071827783, 2331817144329382, 70618845605392] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4323.2.1
    · exact block4329.2.1
    · exact block4330.2.1
    · exact block4331.2.1
    · exact block4332.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([36230351768049072405, 2828447514473298192, 141600917842020262, 2355583410773684, 70066173017819] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4323.2.2
    · exact block4329.2.2
    · exact block4330.2.2
    · exact block4331.2.2
    · exact block4332.2.2


theorem block4321 : Check 14 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
    88630156082763685614 89821403653988346348 91032005389346953565 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([60688560188567951678, 3221563514422433536, 86640335605498716, 2418237606506228, 771007554756073] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4322.1
    · exact block4333.1
    · exact block4334.1
    · exact block4335.1
    · exact block4336.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([61503761888284201796, 3266111197368934489, 87525367309435338, 2378817569048878, 751325569791027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4322.2.1
    · exact block4333.2.1
    · exact block4334.2.1
    · exact block4335.2.1
    · exact block4336.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 16 1 (many cos48 48 21 1 start)))
      (fun i => ([62332853639956987221, 3311303662000694207, 88421838195245208, 2340125012336625, 732146018984731] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4322.2.2
    · exact block4333.2.2
    · exact block4334.2.2
    · exact block4335.2.2
    · exact block4336.2.2


theorem block4268 : Check 15 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
    3966538429203692703576 3993944748426673138955 4022645775900436843854 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([2947636505196665902516, 88630156082763685614, 3128826341400933467, 79791388222043709, 12537672160108319, 1905771649388875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4269.1
    · exact block4321.1
    · exact block4337.1
    · exact block4338.1
    · exact block4339.1
    · exact block4340.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([2961834119035582891483, 89821403653988346348, 3163458237595237721, 79052801363454549, 12193551205671118, 1829848183350681] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4269.2.1
    · exact block4321.2.1
    · exact block4337.2.1
    · exact block4338.2.1
    · exact block4339.2.1
    · exact block4340.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 16 1 (many cos48 48 21 1 start))
      (fun i => ([2977109482491346694316, 91032005389346953565, 3198599113812983216, 78340803362080968, 11859853912869112, 1756949409539964] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4269.2.2
    · exact block4321.2.2
    · exact block4337.2.2
    · exact block4338.2.2
    · exact block4339.2.2
    · exact block4340.2.2


theorem block4344 : Check 12 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
    32273951315801112157 32665469040328572681 33063297287965489867 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([15973194316669667677, 1637014201051676462, 127067084820241354, 4832186569627167, 25211550260684] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4345.1
    · exact block4346.1
    · exact block4347.1
    · exact block4348.1
    · exact block4349.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([16128254309491887369, 1660511812850368785, 128996986933768445, 4899602064555340, 25329722345092] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4345.2.1
    · exact block4346.2.1
    · exact block4347.2.1
    · exact block4348.2.1
    · exact block4349.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([16285987958216241611, 1684370375224350417, 130956840650794625, 4967968036316402, 25448448328066] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4345.2.2
    · exact block4346.2.2
    · exact block4347.2.2
    · exact block4348.2.2
    · exact block4349.2.2


theorem block4343 : Check 13 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
    53958590176102292237 54646222837385870905 55344399005614474395 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([32273951315801112157, 2392459696238203611, 104159691042874105, 1328416517456363, 163711050498066] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4344.1
    · exact block4350.1
    · exact block4351.1
    · exact block4352.1
    · exact block4353.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([32665469040328572681, 2425480618056807567, 105481339714790513, 1336510928861122, 161771857769342] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4344.2.1
    · exact block4350.2.1
    · exact block4351.2.1
    · exact block4352.2.1
    · exact block4353.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([33063297287965489867, 2458979049752573181, 106820069283972685, 1344686457809434, 159855635197047] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4344.2.2
    · exact block4350.2.2
    · exact block4351.2.2
    · exact block4352.2.2
    · exact block4353.2.2


theorem block4342 : Check 14 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
    76653010093499772805 77606431901690834609 78573998532575919955 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([53958590176102292237, 2632797727237977898, 62284091992218419, 3786779587930615, 1002684054164728] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4343.1
    · exact block4354.1
    · exact block4355.1
    · exact block4356.1
    · exact block4357.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([54646222837385870905, 2665171459671396401, 62685373210753058, 3712864722054397, 973547423123650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4343.2.1
    · exact block4354.2.1
    · exact block4355.2.1
    · exact block4356.2.1
    · exact block4357.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([55344399005614474395, 2697966539841081038, 63093609568099797, 3640514349779656, 945257462840821] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4343.2.2
    · exact block4354.2.2
    · exact block4355.2.2
    · exact block4356.2.2
    · exact block4357.2.2


theorem block4341 : Check 15 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
    99346014454068734397 100414354859417108169 101501315420417231795 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([76653010093499772805, 2501868634148168786, 88332381765772639, 16371318115677408, 2137246581461932] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4342.1
    · exact block4358.1
    · exact block4359.1
    · exact block4360.1
    · exact block4361.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([77606431901690834609, 2522810388987080012, 86836833972191951, 15893776328904642, 2047186748254881] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4342.2.1
    · exact block4358.2.1
    · exact block4359.2.1
    · exact block4360.2.1
    · exact block4361.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 2 (many cos48 48 21 1 start))
      (fun i => ([78573998532575919955, 2544114606822831470, 85383931233840784, 15431591674493776, 1960921878917527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4342.2.2
    · exact block4358.2.2
    · exact block4359.2.2
    · exact block4360.2.2
    · exact block4361.2.2


theorem block4034 : Check 16 6 (many cos48 48 21 1 start)
    546211334922642151542493 586179313078833558007081 634104987014452400800534 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 6 (many cos48 48 21 1 start)
      (fun i => ([492114509415664078115137, 3966538429203692703576, 99346014454068734397, 2937308175779110214, 253695762717753397, 34265190943802345, 2629397679819076] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4035.1
    · exact block4268.1
    · exact block4341.1
    · exact block4362.1
    · exact block4363.1
    · exact block4364.1
    · exact block4365.1
  · refine merge cos48 48 (charge 2240 4 2) 15 6 (many cos48 48 21 1 start)
      (fun i => ([531693683514057834580121, 3993944748426673138955, 100414354859417108169, 2923566245493820809, 246484854650032415, 33041109676259335, 2506791214974500] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4035.2.1
    · exact block4268.2.1
    · exact block4341.2.1
    · exact block4362.2.1
    · exact block4363.2.1
    · exact block4364.2.1
    · exact block4365.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 6 (many cos48 48 21 1 start)
      (fun i => ([579213672373062573520218, 4022645775900436843854, 101501315420417231795, 2910832008132995442, 239510216220764558, 31863950267525686, 2389901780055469] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4035.2.2
    · exact block4268.2.2
    · exact block4341.2.2
    · exact block4362.2.2
    · exact block4363.2.2
    · exact block4364.2.2
    · exact block4365.2.2


theorem block4373 : Check 9 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    595597512351901795641 597912543270808586175 600642233535664937594 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([388805029613899651671, 16614170251582886713, 961679185019186337, 26977552279077940, 270189489433980, 118546247652180] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4374.1
    · exact block4375.1
    · exact block4376.1
    · exact block4377.1
    · exact block4378.1
    · exact block4379.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([394028669685880207409, 16377268829165229487, 948736268239605595, 26702795507375841, 270984765374731, 119754433494198] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4374.2.1
    · exact block4375.2.1
    · exact block4376.2.1
    · exact block4377.2.1
    · exact block4378.2.1
    · exact block4379.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([399623161876256560542, 16144017233972677158, 935970223957706384, 26430951107835229, 271788436218053, 120974932783986] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4374.2.2
    · exact block4375.2.2
    · exact block4376.2.2
    · exact block4377.2.2
    · exact block4378.2.2
    · exact block4379.2.2


theorem block4372 : Check 10 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    828903089579493348057 828345807140863625645 828241691846917997702 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([595597512351901795641, 20813852353475615968, 591886935252724882, 14870320836786752, 3556406868676817, 544939571540998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4373.1
    · exact block4380.1
    · exact block4381.1
    · exact block4382.1
    · exact block4383.1
    · exact block4384.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([597912543270808586175, 20547240120092409123, 586370079827329310, 14992518794824418, 3610458077245592, 556916446005470] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4373.2.1
    · exact block4380.2.1
    · exact block4381.2.1
    · exact block4382.2.1
    · exact block4383.2.1
    · exact block4384.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([600642233535664937594, 20284207023500772114, 580915441131030019, 15116570759916643, 3665397006655445, 569156552449099] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4373.2.2
    · exact block4380.2.2
    · exact block4381.2.2
    · exact block4382.2.2
    · exact block4383.2.2
    · exact block4384.2.2


theorem block4371 : Check 11 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    1056058958326347645351 1053830858805790532525 1052087131589896825340 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([828903089579493348057, 19862165452644186391, 544880824803500969, 74523842980526657, 9438819951489017, 686506053473147] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4372.1
    · exact block4385.1
    · exact block4386.1
    · exact block4387.1
    · exact block4388.1
    · exact block4389.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([828345807140863625645, 19669521773118982148, 548388578087521147, 75761483409715285, 9635766241892919, 703463690861975] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4372.2.1
    · exact block4385.2.1
    · exact block4386.2.1
    · exact block4387.2.1
    · exact block4388.2.1
    · exact block4389.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([828241691846917997702, 19479436588800248363, 551983054714239167, 77021626109361807, 9836933638698538, 720840205060929] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4372.2.2
    · exact block4385.2.2
    · exact block4386.2.2
    · exact block4387.2.2
    · exact block4388.2.2
    · exact block4389.2.2


theorem block4370 : Check 12 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    1345262842896022950005 1344135131910643497477 1343545735058503316974 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1056058958326347645351, 21800221709242603823, 1444461989392336917, 157766037940623833, 9911779832193938, 280077491574002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4371.1
    · exact block4390.1
    · exact block4391.1
    · exact block4392.1
    · exact block4393.1
    · exact block4394.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1053830858805790532525, 21794644402788908836, 1467228661271474454, 160638148452016834, 10106593583424964, 284476977173581] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4371.2.1
    · exact block4390.2.1
    · exact block4391.2.1
    · exact block4392.2.1
    · exact block4393.2.1
    · exact block4394.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1052087131589896825340, 21792350248640585457, 1490405865577416323, 163564997875237136, 10305253385427277, 288945570338472] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4371.2.2
    · exact block4390.2.2
    · exact block4391.2.2
    · exact block4392.2.2
    · exact block4393.2.2
    · exact block4394.2.2


theorem block4395 : Check 12 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    35739812159535297102 36094243781952587163 36456546772344914558 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([18901772180749290326, 1598269419395543300, 157348205227067075, 8521349369705519, 177782396342123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4396.1
    · exact block4397.1
    · exact block4398.1
    · exact block4399.1
    · exact block4400.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([18982307523912588819, 1623566540509320777, 160119858335451192, 8676477279067188, 180003811528344] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4396.2.1
    · exact block4397.2.1
    · exact block4398.2.1
    · exact block4399.2.1
    · exact block4400.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([19065885685059228838, 1649303972372878964, 162942131800354949, 8834440542392227, 182252983598998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4396.2.2
    · exact block4397.2.2
    · exact block4398.2.2
    · exact block4399.2.2
    · exact block4400.2.2


theorem block4369 : Check 13 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    1825123047876518376193 1829494896523427932739 1834516745590468784802 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1345262842896022950005, 35739812159535297102, 2729264102276319044, 162314438628234670, 3825813824217716, 9346809171954] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4370.1
    · exact block4395.1
    · exact block4401.1
    · exact block4402.1
    · exact block4403.1
    · exact block4404.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1344135131910643497477, 36094243781952587163, 2772927761582636294, 164874539163022316, 3874436866924310, 9320236168181] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4370.2.1
    · exact block4395.2.1
    · exact block4401.2.1
    · exact block4402.2.1
    · exact block4403.2.1
    · exact block4404.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1343545735058503316974, 36456546772344914558, 2817332051942075245, 167475853667803620, 3923687972128174, 9293738711529] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4370.2.2
    · exact block4395.2.2
    · exact block4401.2.2
    · exact block4402.2.2
    · exact block4403.2.2
    · exact block4404.2.2


theorem block4406 : Check 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    34096136202746788644 34489561920243777806 34890250617677758283 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([17125536893886091076, 1656666554489725691, 145838885513943873, 6740941464054068, 88968359906807] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4407.1
    · exact block4408.1
    · exact block4409.1
    · exact block4410.1
    · exact block4411.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([17255186938552244046, 1681949287165883729, 148255322471334909, 6850527860727183, 89753344322266] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4407.2.1
    · exact block4408.2.1
    · exact block4409.2.1
    · exact block4410.2.1
    · exact block4411.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([17387715921098008715, 1707649290300677337, 150712943587180903, 6961906375161425, 90545254801475] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4407.2.2
    · exact block4408.2.2
    · exact block4409.2.2
    · exact block4410.2.2
    · exact block4411.2.2


theorem block4405 : Check 13 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    58430119752939377908 59186728477320748838 59956288238061150275 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([34096136202746788644, 2626127697207613784, 135334394505913610, 2374259554095214, 60012416169094] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4406.1
    · exact block4412.1
    · exact block4413.1
    · exact block4414.1
    · exact block4415.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([34489561920243777806, 2665595268621333720, 137278719416529073, 2398807683213863, 59581015422494] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4406.2.1
    · exact block4412.2.1
    · exact block4413.2.1
    · exact block4414.2.1
    · exact block4415.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([34890250617677758283, 2705687464578964094, 139251487338277191, 2423617630626636, 59152715810894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4406.2.2
    · exact block4412.2.2
    · exact block4413.2.2
    · exact block4414.2.2
    · exact block4415.2.2


theorem block4368 : Check 14 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    2541049341066545309593 2554760343745191217447 2569276265265706500624 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1825123047876518376193, 58430119752939377908, 3113619423322370076, 86000581974219577, 2216118275541598, 718209617420540] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4369.1
    · exact block4405.1
    · exact block4416.1
    · exact block4417.1
    · exact block4418.1
    · exact block4419.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1829494896523427932739, 59186728477320748838, 3156257211000269087, 86886339913890139, 2181882650633452, 700506355723299] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4369.2.1
    · exact block4405.2.1
    · exact block4416.2.1
    · exact block4417.2.1
    · exact block4418.2.1
    · exact block4419.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([1834516745590468784802, 59956288238061150275, 3199506290250523388, 87783267006321045, 2148258265442932, 683239464504981] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4369.2.2
    · exact block4405.2.2
    · exact block4416.2.2
    · exact block4417.2.2
    · exact block4418.2.2
    · exact block4419.2.2


theorem block4422 : Check 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    31783953491513954858 32162267468517169091 32546717935564170903 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([15786089749388627682, 1601714479639162339, 126134592707105994, 4889561449761654, 28232103069480] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4423.1
    · exact block4424.1
    · exact block4425.1
    · exact block4426.1
    · exact block4427.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([15933008171908883011, 1624627477115932473, 128046969805141777, 4958070308601085, 28372155136808] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4423.2.1
    · exact block4424.2.1
    · exact block4425.2.1
    · exact block4426.2.1
    · exact block4427.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([16082511339327963311, 1647891613714873271, 129988996627722680, 5027548781888283, 28512901965753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4423.2.2
    · exact block4424.2.2
    · exact block4425.2.2
    · exact block4426.2.2
    · exact block4427.2.2


theorem block4421 : Check 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    53209208918460922930 53879575386229988323 54560247112464713839 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([31783953491513954858, 2359137227170497564, 104423989281653659, 1360654785685380, 152557105085474] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4422.1
    · exact block4428.1
    · exact block4429.1
    · exact block4430.1
    · exact block4431.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([32162267468517169091, 2391634232770812258, 105749924403505568, 1369464773372038, 150812319642645] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4422.2.1
    · exact block4428.2.1
    · exact block4429.2.1
    · exact block4430.2.1
    · exact block4431.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([32546717935564170903, 2424600511316619994, 107093006961447981, 1378359983303665, 149087489194635] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4422.2.2
    · exact block4428.2.2
    · exact block4429.2.2
    · exact block4430.2.2
    · exact block4431.2.2


theorem block4420 : Check 14 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    75729321943962439178 76663823704751192771 77612188932848027527 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([53209208918460922930, 2611230377414729227, 62492348853457378, 3592946921634143, 967458263025799] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4421.1
    · exact block4432.1
    · exact block4433.1
    · exact block4434.1
    · exact block4435.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([53879575386229988323, 2643318693746064677, 62912168566913323, 3524041955037445, 939836274098065] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4421.2.1
    · exact block4432.2.1
    · exact block4433.2.1
    · exact block4434.2.1
    · exact block4435.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([54560247112464713839, 2675823904313407057, 63338847268229444, 3456568895909497, 913002923090417] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4421.2.2
    · exact block4432.2.2
    · exact block4433.2.2
    · exact block4434.2.2
    · exact block4435.2.2


theorem block4367 : Check 15 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    3405838010706779764701 3429587509568955478989 3454299169889725388838 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([2541049341066545309593, 75729321943962439178, 2483181136752749024, 85505722992067174, 15765240579293062, 2078988899727609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4368.1
    · exact block4420.1
    · exact block4436.1
    · exact block4437.1
    · exact block4438.1
    · exact block4439.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([2554760343745191217447, 76663823704751192771, 2504285466918841095, 84110219493297439, 15311632488102438, 1992560655834371] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4368.2.1
    · exact block4420.2.1
    · exact block4436.2.1
    · exact block4437.2.1
    · exact block4438.2.1
    · exact block4439.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([2569276265265706500624, 77612188932848027527, 2525744042217069034, 82754362185326252, 14872417729010364, 1909725428403822] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4368.2.2
    · exact block4420.2.2
    · exact block4436.2.2
    · exact block4437.2.2
    · exact block4438.2.2
    · exact block4439.2.2


theorem block4443 : Check 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    28593659059240324276 28921837433583141589 29254763510870531060 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([14403813073155131740, 1452793031082348693, 102640869787020786, 3252955636437061, 1642635744886] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4444.1
    · exact block4445.1
    · exact block4446.1
    · exact block4447.1
    · exact block4448.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([14544898685204615653, 1471857925974018892, 104030673974449364, 3291026613677484, 1644597619411] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4444.2.1
    · exact block4445.2.1
    · exact block4446.2.1
    · exact block4447.2.1
    · exact block4448.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([14688127601330947972, 1491189044389619564, 105439650689005812, 3329549778034176, 1646561837091] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4444.2.2
    · exact block4445.2.2
    · exact block4446.2.2
    · exact block4447.2.2
    · exact block4448.2.2


theorem block4442 : Check 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    46375708718591352164 46920588011382978957 47472986556903316228 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([28593659059240324276, 1992807926779070511, 75238483104108473, 921119734442891, 274176194855496] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4443.1
    · exact block4449.1
    · exact block4450.1
    · exact block4451.1
    · exact block4452.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([28921837433583141589, 2017453997609063183, 76056862052249542, 919819295364737, 269980638854457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4443.2.1
    · exact block4449.2.1
    · exact block4450.2.1
    · exact block4451.2.1
    · exact block4452.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([29254763510870531060, 2042418681937614372, 76884400946939982, 918574351434364, 265849284963186] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4443.2.2
    · exact block4449.2.2
    · exact block4450.2.2
    · exact block4451.2.2
    · exact block4452.2.2


theorem block4441 : Check 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    64242230285371208868 64960076009368678037 65687769184193816436 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([46375708718591352164, 2066521872387755596, 47420486145440064, 5531200869470534, 1203530772762082] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4442.1
    · exact block4453.1
    · exact block4454.1
    · exact block4455.1
    · exact block4456.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([46920588011382978957, 2088576282715859268, 47457632949339513, 5414070140743003, 1165268810681283] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4442.2.1
    · exact block4453.2.1
    · exact block4454.2.1
    · exact block4455.2.1
    · exact block4456.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([47472986556903316228, 2110889768709183419, 47500976720105535, 5299670759943822, 1128223251018607] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4442.2.2
    · exact block4453.2.2
    · exact block4454.2.2
    · exact block4455.2.2
    · exact block4456.2.2


theorem block4440 : Check 15 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
    83396041162472425548 84114983864239110341 84848372879900397012 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([64242230285371208868, 1992784652992355981, 105882919910354764, 19811283470440452, 2273906516235002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4441.1
    · exact block4457.1
    · exact block4458.1
    · exact block4459.1
    · exact block4460.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([64960076009368678037, 2002327074937876330, 103617390377828568, 19208489428090020, 2175139037540962] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4441.2.1
    · exact block4457.2.1
    · exact block4458.2.1
    · exact block4459.2.1
    · exact block4460.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 17 1 (many cos48 48 21 1 start)))
      (fun i => ([65687769184193816436, 2012166600810109252, 101414776781979214, 18625801932093982, 2080661539449875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4441.2.2
    · exact block4457.2.2
    · exact block4458.2.2
    · exact block4459.2.2
    · exact block4460.2.2


theorem block4366 : Check 16 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
    4379243234694111759461 4408119695785100209815 4438180963188285047718 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([3405838010706779764701, 83396041162472425548, 2799710749340975564, 305012744914642440, 37179650959855485, 2530959969027585] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4367.1
    · exact block4440.1
    · exact block4461.1
    · exact block4462.1
    · exact block4463.1
    · exact block4464.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([3429587509568955478989, 84114983864239110341, 2768709993421183687, 296122534579338097, 35835764774747559, 2415121518107108] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4367.2.1
    · exact block4440.2.1
    · exact block4461.2.1
    · exact block4462.2.1
    · exact block4463.2.1
    · exact block4464.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 17 1 (many cos48 48 21 1 start))
      (fun i => ([3454299169889725388838, 84848372879900397012, 2738967805862176995, 287526525424238754, 34543543957550988, 2304584828919675] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4367.2.2
    · exact block4440.2.2
    · exact block4461.2.2
    · exact block4462.2.2
    · exact block4463.2.2
    · exact block4464.2.2


theorem block4469 : Check 12 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
    24833447594432741833 25097890914354338061 25365755939929471092 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([12842161194310534457, 1251987117395002611, 79633779870091939, 2002741031328929, 5689442340889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4470.1
    · exact block4471.1
    · exact block4472.1
    · exact block4473.1
    · exact block4474.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([12964561937520459685, 1266828703838590370, 80579579093341263, 2021831836926674, 5676818956971] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4470.2.1
    · exact block4471.2.1
    · exact block4472.2.1
    · exact block4473.2.1
    · exact block4474.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([13088614180688212580, 1281856556582150739, 81536801484830307, 2041107605338394, 5664223581039] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4470.2.2
    · exact block4471.2.2
    · exact block4472.2.2
    · exact block4473.2.2
    · exact block4474.2.2


theorem block4468 : Check 13 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
    38946309946052404905 39361738941419108005 39782307217632764636 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([24833447594432741833, 1604122332540319994, 51709818916027672, 1011761348327338, 404479635372761] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4469.1
    · exact block4475.1
    · exact block4476.1
    · exact block4477.1
    · exact block4478.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([25097890914354338061, 1621666000916597769, 52171297171246978, 1001790608790976, 396974258796818] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4469.2.1
    · exact block4475.2.1
    · exact block4476.2.1
    · exact block4477.2.1
    · exact block4478.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([25365755939929471092, 1639410051439589417, 52637276380482368, 991953208343315, 389608149250956] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4469.2.2
    · exact block4475.2.2
    · exact block4476.2.2
    · exact block4477.2.2
    · exact block4478.2.2


theorem block4467 : Check 14 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
    52806176374437230393 53319970563384998101 53840511963731303028 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([38946309946052404905, 1573864355847043076, 41700676796892108, 7681566839079989, 1395324977031915] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4468.1
    · exact block4479.1
    · exact block4480.1
    · exact block4481.1
    · exact block4482.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([39361738941419108005, 1587795664491365419, 41419005094656111, 7507757843580592, 1347620798040071] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4468.2.1
    · exact block4479.2.1
    · exact block4480.2.1
    · exact block4481.2.1
    · exact block4482.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([39782307217632764636, 1601881490537659292, 41145911974684051, 7338317921567903, 1301547557167121] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4468.2.2
    · exact block4479.2.2
    · exact block4480.2.2
    · exact block4481.2.2
    · exact block4482.2.2


theorem block4466 : Check 15 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
    69879980878608025553 70291456962950273181 70715158920853801628 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([52806176374437230393, 1637931012912164929, 132924004410128234, 23199469549294192, 2362329340811498] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4467.1
    · exact block4483.1
    · exact block4484.1
    · exact block4485.1
    · exact block4486.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([53319970563384998101, 1637749867576290380, 129766613923146077, 22467627691527081, 2257789916911225] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4467.2.1
    · exact block4483.2.1
    · exact block4484.2.1
    · exact block4485.2.1
    · exact block4486.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([53840511963731303028, 1637876580450390383, 126698322785023778, 21760891886938500, 2157876643548304] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4467.2.2
    · exact block4483.2.2
    · exact block4484.2.2
    · exact block4485.2.2
    · exact block4486.2.2


theorem block4465 : Check 16 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
    102791374796304388313 102515923222432126077 102275846484231923308 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([69879980878608025553, 2871302408208951981, 360173616115659542, 39343940428567378, 2362610720922613] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4466.1
    · exact block4487.1
    · exact block4488.1
    · exact block4489.1
    · exact block4490.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([70291456962950273181, 2823201717610279693, 349557551427052807, 37916951256153771, 2258052759589207] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4466.2.1
    · exact block4487.2.1
    · exact block4488.2.1
    · exact block4489.2.1
    · exact block4490.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 2 (many cos48 48 21 1 start))
      (fun i => ([70715158920853801628, 2776708887113542286, 339294243739815736, 36544520753096660, 2158122038444538] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4466.2.2
    · exact block4487.2.2
    · exact block4488.2.2
    · exact block4489.2.2
    · exact block4490.2.2


theorem block4033 : Check 17 6 (many cos48 48 21 1 start)
    606073254259265274730021 646340957816887636773817 694583696858877756754478 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 6 (many cos48 48 21 1 start)
      (fun i => ([546211334922642151542493, 4379243234694111759461, 102791374796304388313, 6136318437534907052, 639251101623546209, 42789598738885717, 1112736912757798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4034.1
    · exact block4366.1
    · exact block4465.1
    · exact block4491.1
    · exact block4492.1
    · exact block4493.1
    · exact block4494.1
  · refine merge cos48 48 (charge 2240 4 2) 16 6 (many cos48 48 21 1 start)
      (fun i => ([586179313078833558007081, 4408119695785100209815, 102515923222432126077, 5978772247634671499, 619369296989418247, 41311289251036411, 1078700808466786] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4034.2.1
    · exact block4366.2.1
    · exact block4465.2.1
    · exact block4491.2.1
    · exact block4492.2.1
    · exact block4493.2.1
    · exact block4494.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 6 (many cos48 48 21 1 start)
      (fun i => ([634104987014452400800534, 4438180963188285047718, 102275846484231923308, 5826394718445398913, 600164264966817978, 39885382281552483, 1045705791590083] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4034.2.2
    · exact block4366.2.2
    · exact block4465.2.2
    · exact block4491.2.2
    · exact block4492.2.2
    · exact block4493.2.2
    · exact block4494.2.2


theorem block4503 : Check 9 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
    518601562745434997915 520594852623770513899 522908271314872990740 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([341768530955554456901, 14327241196485600327, 797057487080339592, 20656492824474538, 270647566837241, 129659703312867] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4504.1
    · exact block4505.1
    · exact block4506.1
    · exact block4507.1
    · exact block4508.1
    · exact block4509.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([346062664447987636081, 14137910915208744825, 787238199885351824, 20469881131081708, 272089910733298, 131042029254879] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4504.2.1
    · exact block4505.2.1
    · exact block4506.2.1
    · exact block4507.2.1
    · exact block4508.2.1
    · exact block4509.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 18 1 (many cos48 48 21 1 start))
      (fun i => ([350644837269864975762, 13951283327351711129, 777541884409277447, 20285048317450940, 273543484575443, 132439092427974] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block4504.2.2
    · exact block4505.2.2
    · exact block4506.2.2
    · exact block4507.2.2
    · exact block4508.2.2
    · exact block4509.2.2

end C710.BallCount.Grid.Fast.Ball7
