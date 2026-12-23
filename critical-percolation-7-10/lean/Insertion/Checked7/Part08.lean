module

public import Insertion.Checked7.Part07

@[expose] public section

namespace C710.BallCount.Grid.Fast.Ball7
open Finset

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem block10309 : Check 13 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    34012821755751387241 34340418597325820554 34672041466446557398 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([21519452601932371985, 1405744830352358159, 50786876582809532, 751343375819605, 280155311655866] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10310.1
    · exact block10316.1
    · exact block10317.1
    · exact block10318.1
    · exact block10319.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([21717761954089735778, 1420569813395264874, 51240619337486993, 747191184484282, 275822129423808] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10310.2.1
    · exact block10316.2.1
    · exact block10317.2.1
    · exact block10318.2.1
    · exact block10319.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([21918682869965951550, 1435558477115112279, 51698618125696962, 743095282552597, 271555968831089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10310.2.2
    · exact block10316.2.2
    · exact block10317.2.2
    · exact block10318.2.2
    · exact block10319.2.2


theorem block10272 : Check 14 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
    1546293096142527492727 1553518608414596325966 1561064413456937219396 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1146146045327668782949, 34012821755751387241, 1418713517076336905, 35104016589057249, 5354322352503312, 1050795592703634] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10273.1
    · exact block10309.1
    · exact block10320.1
    · exact block10321.1
    · exact block10322.1
    · exact block10323.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1149613704711468606930, 34340418597325820554, 1431195273015926465, 35005344265790765, 5248171713891942, 1019547839307448] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10273.2.1
    · exact block10309.2.1
    · exact block10320.2.1
    · exact block10321.2.1
    · exact block10322.2.1
    · exact block10323.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1153355693840387231120, 34672041466446557398, 1443804803008883981, 34911367601518530, 5144351072040521, 989229307635343] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10273.2.2
    · exact block10309.2.2
    · exact block10320.2.2
    · exact block10321.2.2
    · exact block10322.2.2
    · exact block10323.2.2


theorem block10326 : Check 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    18969508315259276280 19138498747577077881 19309435766549089476 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10159214617015156360, 927017317249887682, 56457561721837126, 1214890731270967, 18573470016031] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10327.1
    · exact block10328.1
    · exact block10329.1
    · exact block10330.1
    · exact block10331.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10238201655397439329, 936532091107939288, 57023835982260655, 1224134829313502, 18499075239779] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10327.2.1
    · exact block10328.2.1
    · exact block10329.2.1
    · exact block10330.2.1
    · exact block10331.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10318168084626525796, 946150132087382913, 57595892036677497, 1233450521502882, 18424978446764] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10327.2.2
    · exact block10328.2.2
    · exact block10329.2.2
    · exact block10330.2.2
    · exact block10331.2.2


theorem block10325 : Check 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    28964931404696129168 29223904359839912537 29485708020784444060 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([18969508315259276280, 1142099166919766275, 33992039426024150, 1126207265870448, 423885959143047] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10326.1
    · exact block10332.1
    · exact block10333.1
    · exact block10334.1
    · exact block10335.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([19138498747577077881, 1152716951164286357, 34225327297391701, 1112774221710203, 415835794776030] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10326.2.1
    · exact block10332.2.1
    · exact block10333.2.1
    · exact block10334.2.1
    · exact block10335.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([19309435766549089476, 1163438144973789074, 34460643704785365, 1099519665890807, 407938513855463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10326.2.2
    · exact block10332.2.2
    · exact block10333.2.2
    · exact block10334.2.2
    · exact block10335.2.2


theorem block10324 : Check 14 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    38821200419356622664 39124997662805295305 39432621739826793356 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([28964931404696129168, 1090009707512456573, 36170351132809118, 7750711217839956, 1255010525158968] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10325.1
    · exact block10336.1
    · exact block10337.1
    · exact block10338.1
    · exact block10339.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([29223904359839912537, 1097506175332527603, 35789804521337345, 7583127747447681, 1214281492171242] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10325.2.1
    · exact block10336.2.1
    · exact block10337.2.1
    · exact block10338.2.1
    · exact block10339.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([29485708020784444060, 1105083246695592098, 35417647716887952, 7419569136401287, 1174874244216280] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10325.2.2
    · exact block10336.2.2
    · exact block10337.2.2
    · exact block10338.2.2
    · exact block10339.2.2


theorem block10271 : Check 15 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
    1996276563804959766167 2006081491730532223424 2016262329246684242108 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1546293096142527492727, 38821200419356622664, 1246448421749210950, 127653016093545353, 20517708308547019, 1870895210319345] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10272.1
    · exact block10324.1
    · exact block10340.1
    · exact block10341.1
    · exact block10342.1
    · exact block10343.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1553518608414596325966, 39124997662805295305, 1241943988853733971, 124796972790203423, 19923553368150775, 1797032533289054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10272.2.1
    · exact block10324.2.1
    · exact block10340.2.1
    · exact block10341.2.1
    · exact block10342.2.1
    · exact block10343.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1561064413456937219396, 39432621739826793356, 1237685357494687908, 122015140853420152, 19347975915023994, 1726085944251286] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10272.2.2
    · exact block10324.2.2
    · exact block10340.2.2
    · exact block10341.2.2
    · exact block10342.2.2
    · exact block10343.2.2


theorem block10347 : Check 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    15874967043789443890 16004205669253189828 16134748559458363360 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([8799618242717521418, 762075941043776066, 39930999179462045, 606571313794262, 61688148325530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10348.1
    · exact block10349.1
    · exact block10350.1
    · exact block10351.1
    · exact block10352.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([8865499088603198596, 768969187668939754, 40269438349363554, 609585678432494, 61238575244256] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10348.2.1
    · exact block10349.2.1
    · exact block10350.2.1
    · exact block10351.2.1
    · exact block10352.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([8932088458260139144, 775928064456817441, 40610796721055630, 612618368159588, 60792278577672] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10348.2.2
    · exact block10349.2.2
    · exact block10350.2.2
    · exact block10351.2.2
    · exact block10352.2.2


theorem block10346 : Check 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    23364193223120719250 23548901415278463220 23735420069692677616 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([15874967043789443890, 860717035024482410, 22202636268706830, 1923165247939631, 567833797023998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10347.1
    · exact block10353.1
    · exact block10354.1
    · exact block10355.1
    · exact block10356.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([16004205669253189828, 867551673147735902, 22280438968598452, 1895808948185044, 555371203443870] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10347.2.1
    · exact block10353.2.1
    · exact block10354.2.1
    · exact block10355.2.1
    · exact block10356.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([16134748559458363360, 874443980728877002, 22359360032889344, 1868878420944978, 543182133982168] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10347.2.2
    · exact block10353.2.2
    · exact block10354.2.2
    · exact block10355.2.2
    · exact block10356.2.2


theorem block10345 : Check 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    31256465478658617858 31442360629361203804 31631096848733793464 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([23364193223120719250, 808692573993389959, 44753402261333407, 10191943274354164, 1406739033715245] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10346.1
    · exact block10357.1
    · exact block10358.1
    · exact block10359.1
    · exact block10360.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([23548901415278463220, 811970082360534538, 44056572529651645, 9956424582536474, 1358451740353602] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10346.2.1
    · exact block10357.2.1
    · exact block10358.2.1
    · exact block10359.2.1
    · exact block10360.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([23735420069692677616, 815305667934625719, 43374205693912456, 9726917120024357, 1311821941839483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10346.2.2
    · exact block10357.2.2
    · exact block10358.2.2
    · exact block10359.2.2
    · exact block10360.2.2


theorem block10344 : Check 15 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    45517041007708628442 45494450082876435012 45480625288454736024 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([31256465478658617858, 1193435648702761169, 164111948945965962, 23265926147193268, 1868370500909598] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10345.1
    · exact block10361.1
    · exact block10362.1
    · exact block10363.1
    · exact block10364.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([31442360629361203804, 1181734185748758058, 160299579616049601, 22572236130847534, 1794656284553452] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10345.2.1
    · exact block10361.2.1
    · exact block10362.2.1
    · exact block10363.2.1
    · exact block10364.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([31631096848733793464, 1170374619684560472, 156588713588311544, 21900648443799408, 1723850370212542] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10345.2.2
    · exact block10361.2.2
    · exact block10362.2.2
    · exact block10363.2.2
    · exact block10364.2.2


theorem block10270 : Check 16 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
    2596982715859323115243 2603371304599470737648 2610312592724183782860 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([1996276563804959766167, 45517041007708628442, 2844546989110240466, 365204848529016769, 31210430802240581, 1270002073964313] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10271.1
    · exact block10344.1
    · exact block10365.1
    · exact block10366.1
    · exact block10367.1
    · exact block10368.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([2006081491730532223424, 45494450082876435012, 2785986814288884827, 355590166626744130, 30241408670152887, 1228545152094052] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10271.2.1
    · exact block10344.2.1
    · exact block10365.2.1
    · exact block10366.2.1
    · exact block10367.2.1
    · exact block10368.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([2016262329246684242108, 45480625288454736024, 2729028961828600934, 346256749248372681, 29303525642631154, 1188441516494886] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10271.2.2
    · exact block10344.2.2
    · exact block10365.2.2
    · exact block10366.2.2
    · exact block10367.2.2
    · exact block10368.2.2


theorem block10373 : Check 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    12712524420034276042 12803777825622168238 12895837539761079168 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([7342053179440901426, 590316927082542154, 26453713370288011, 348781788684247, 117855363014326] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10374.1
    · exact block10375.1
    · exact block10376.1
    · exact block10377.1
    · exact block10378.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([7391946800515124390, 594936581188419265, 26638025327663762, 348720333424254, 116669816636457] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10374.2.1
    · exact block10375.2.1
    · exact block10376.2.1
    · exact block10377.2.1
    · exact block10378.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([7442311139634884024, 599594182260342528, 26823652732518035, 348666791437067, 115496196064746] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10374.2.2
    · exact block10375.2.2
    · exact block10376.2.2
    · exact block10377.2.2
    · exact block10378.2.2


theorem block10372 : Check 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    18120905956471322962 18241833831306415382 18363865675456086848 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([12712524420034276042, 614116970640642696, 16273431575320297, 2933090046247672, 689033251518295] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10373.1
    · exact block10379.1
    · exact block10380.1
    · exact block10381.1
    · exact block10382.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([12803777825622168238, 618128544204379769, 16244194730638984, 2887771348300576, 672393460515934] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10373.2.1
    · exact block10379.2.1
    · exact block10380.2.1
    · exact block10381.2.1
    · exact block10382.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([12895837539761079168, 622169834505785545, 16216146644645723, 2843232874676490, 656155511723643] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10373.2.2
    · exact block10379.2.2
    · exact block10380.2.2
    · exact block10381.2.2
    · exact block10382.2.2


theorem block10371 : Check 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    24852754591038190826 24939231991227982190 25028070613866453416 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([18120905956471322962, 615397708544371303, 58039374258267428, 12249993125851275, 1482637749139898] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10372.1
    · exact block10383.1
    · exact block10384.1
    · exact block10385.1
    · exact block10386.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([18241833831306415382, 615453830540941176, 57014023981378791, 11954509591488751, 1430414569581649] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10372.2.1
    · exact block10383.2.1
    · exact block10384.2.1
    · exact block10385.2.1
    · exact block10386.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([18363865675456086848, 615567228304074728, 56010336543166533, 11666829414339102, 1380030855182543] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10372.2.2
    · exact block10383.2.2
    · exact block10384.2.2
    · exact block10385.2.2
    · exact block10386.2.2


theorem block10370 : Check 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    40330735461123852570 40137700457741009510 39954372245953653096 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([24852754591038190826, 1242373364719828209, 196697566765366591, 24693699417101810, 1753373038186248] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10371.1
    · exact block10387.1
    · exact block10388.1
    · exact block10389.1
    · exact block10390.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([24939231991227982190, 1224345527959288382, 192090797564395483, 23954501185541978, 1686316459742836] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10371.2.1
    · exact block10387.2.1
    · exact block10388.2.1
    · exact block10389.2.1
    · exact block10390.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([25028070613866453416, 1206768112017347911, 187607017488613245, 23238722674295070, 1621824415266017] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10371.2.2
    · exact block10387.2.2
    · exact block10388.2.2
    · exact block10389.2.2
    · exact block10390.2.2


theorem block10369 : Check 16 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    76617501983826327850 75588466878096552582 74591911138676735872 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([40330735461123852570, 3227896228932138599, 395729714112336333, 29711327009524171, 957568015282564] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10370.1
    · exact block10391.1
    · exact block10392.1
    · exact block10393.1
    · exact block10394.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([40137700457741009510, 3157647244879329511, 385510998668600385, 28826207169600195, 930366490455719] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10370.2.1
    · exact block10391.2.1
    · exact block10392.2.1
    · exact block10393.2.1
    · exact block10394.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([39954372245953653096, 3089262443324412754, 375583136883299323, 27968158065905642, 903937676226028] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10370.2.2
    · exact block10391.2.2
    · exact block10392.2.2
    · exact block10393.2.2
    · exact block10394.2.2


theorem block10269 : Check 17 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
    3666708378366624108359 3655623229646723097212 3645606371130982352244 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([2596982715859323115243, 76617501983826327850, 6504942442351444025, 522022374737587644, 19888460680827535, 2441922085603] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10270.1
    · exact block10369.1
    · exact block10395.1
    · exact block10396.1
    · exact block10397.1
    · exact block10398.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([2603371304599470737648, 75588466878096552582, 6351895534651196022, 509221645808974855, 19420314845447785, 2438371411927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10270.2.1
    · exact block10369.2.1
    · exact block10395.2.1
    · exact block10396.2.1
    · exact block10397.2.1
    · exact block10398.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([2610312592724183782860, 74591911138676735872, 6202925423195744881, 496756277894102658, 18963374328054594, 2434825901102] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10270.2.2
    · exact block10369.2.2
    · exact block10395.2.2
    · exact block10396.2.2
    · exact block10397.2.2
    · exact block10398.2.2


theorem block10404 : Check 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    9938630702380609569 10000204782844731965 10062258961277030902 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([5985513061522585817, 441468953381893418, 16973207330020435, 351205936782156, 173152994084811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10405.1
    · exact block10406.1
    · exact block10407.1
    · exact block10408.1
    · exact block10409.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([6021207105333213013, 444433806959798818, 17067491586581843, 349084993069482, 171043998558797] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10405.2.1
    · exact block10406.2.1
    · exact block10407.2.1
    · exact block10408.2.1
    · exact block10409.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([6057199728146658646, 447419543277504975, 17162337111989563, 346982036704938, 168960690501558] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10405.2.2
    · exact block10406.2.2
    · exact block10407.2.2
    · exact block10408.2.2
    · exact block10409.2.2


theorem block10403 : Check 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    13871420062657490657 13945452510889452237 14020178141060615990 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([9938630702380609569, 429417015037120530, 15013205886823722, 3900331252931594, 770356162646032] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10404.1
    · exact block10410.1
    · exact block10411.1
    · exact block10412.1
    · exact block10413.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10000204782844731965, 431592838487304442, 14904864275675516, 3836784168895233, 750699007839056] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10404.2.1
    · exact block10410.2.1
    · exact block10411.2.1
    · exact block10412.2.1
    · exact block10413.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10062258961277030902, 433784282773967431, 14798315683813983, 3774395189857532, 731543444054314] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10404.2.2
    · exact block10410.2.2
    · exact block10411.2.2
    · exact block10412.2.2
    · exact block10413.2.2


theorem block10402 : Check 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    20132730148009285401 20145843779984617709 20161181682792440694 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([13871420062657490657, 510087438486269229, 71753013083736198, 13591477039238637, 1475687387270986] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10403.1
    · exact block10414.1
    · exact block10415.1
    · exact block10416.1
    · exact block10417.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([13945452510889452237, 507844180112154176, 70442087505460350, 13257702093740834, 1423828816698561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10403.2.1
    · exact block10414.2.1
    · exact block10415.2.1
    · exact block10416.2.1
    · exact block10417.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([14020178141060615990, 505669133433811444, 69159144613064192, 12932822531487291, 1373792658762452] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10403.2.2
    · exact block10414.2.2
    · exact block10415.2.2
    · exact block10416.2.2
    · exact block10417.2.2


theorem block10401 : Check 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    36926442629929378009 36612312255159471117 36308604231205960390 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([20132730148009285401, 1341183905744022316, 218831007142463244, 24611979011289959, 1544608511719846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10402.1
    · exact block10418.1
    · exact block10419.1
    · exact block10420.1
    · exact block10421.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([20145843779984617709, 1318444778275281308, 213774052871728286, 23890856763716206, 1489097725762843] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10402.2.1
    · exact block10418.2.1
    · exact block10419.2.1
    · exact block10420.2.1
    · exact block10421.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([20161181682792440694, 1296240250450194573, 208849592604694195, 23191906617042557, 1435581909621288] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10402.2.2
    · exact block10418.2.2
    · exact block10419.2.2
    · exact block10420.2.2
    · exact block10421.2.2


theorem block10400 : Check 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    75500697417871890409 74314278546632104245 73160968641874858542 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([36926442629929378009, 3512011527654983186, 400974321839494986, 26401034777728163, 621608104216627] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10401.1
    · exact block10422.1
    · exact block10423.1
    · exact block10424.1
    · exact block10425.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([36612312255159471117, 3435741921484395147, 391038150150320336, 25668683008709830, 607341231941833] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10401.2.1
    · exact block10422.2.1
    · exact block10423.2.1
    · exact block10424.2.1
    · exact block10425.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([36308604231205960390, 3361417400696715120, 381371042538122591, 24957054852350623, 593401806563442] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10401.2.2
    · exact block10422.2.2
    · exact block10423.2.2
    · exact block10424.2.2
    · exact block10425.2.2


theorem block10399 : Check 17 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    141028147824667328609 138364013269892089669 135769892994020686774 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([75500697417871890409, 6688879890134858617, 481157734603108000, 14604593667810111, 79916117003357] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10400.1
    · exact block10426.1
    · exact block10427.1
    · exact block10428.1
    · exact block10429.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([74314278546632104245, 6538278355439961833, 470189565267862919, 14302155168560760, 80584244852274] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10400.2.1
    · exact block10426.2.1
    · exact block10427.2.1
    · exact block10428.2.1
    · exact block10429.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([73160968641874858542, 6391468336924347307, 459486810290174918, 14006065076592425, 81257958493384] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10400.2.2
    · exact block10426.2.2
    · exact block10427.2.2
    · exact block10428.2.2
    · exact block10429.2.2


theorem block10268 : Check 18 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
    5485763731793367115849 5439572528954734780846 5395346715668746515600 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([3666708378366624108359, 141028147824667328609, 9406618908278502873, 393819052826140868, 10877105691039555, 4169567736099145] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10269.1
    · exact block10399.1
    · exact block10430.1
    · exact block10431.1
    · exact block10432.1
    · exact block10433.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([3655623229646723097212, 138364013269892089669, 9208094947827559804, 386886950582212220, 11158970807927382, 4427968274288332] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10269.2.1
    · exact block10399.2.1
    · exact block10430.2.1
    · exact block10431.2.1
    · exact block10432.2.1
    · exact block10433.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([3645606371130982352244, 135769892994020686774, 9014163839062083910, 380100984015176988, 11453825857695445, 4702382663879518] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10269.2.2
    · exact block10399.2.2
    · exact block10430.2.2
    · exact block10431.2.2
    · exact block10432.2.2
    · exact block10433.2.2


theorem block10440 : Check 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    7800154791148756615 7841522084163297965 7883180294496262173 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([4881684589852780223, 329106155614596541, 11112907953550546, 482666298650595, 216615246073245] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10441.1
    · exact block10442.1
    · exact block10443.1
    · exact block10444.1
    · exact block10445.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([4906863332499889885, 331011939671516535, 11159515882119053, 478630952126428, 213666415773302] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10441.2.1
    · exact block10442.2.1
    · exact block10443.2.1
    · exact block10444.2.1
    · exact block10445.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([4932232269625031365, 332929320879693625, 11206378776262336, 474632610836083, 210757728539443] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10441.2.2
    · exact block10442.2.2
    · exact block10443.2.2
    · exact block10444.2.2
    · exact block10445.2.2


theorem block10439 : Check 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    10813392829247315231 10856631145130528405 10900353189011373797 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([7800154791148756615, 307824286748746032, 16240140443393309, 4624579459360217, 805864422976500] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10440.1
    · exact block10446.1
    · exact block10447.1
    · exact block10448.1
    · exact block10449.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([7841522084163297965, 308913893352885400, 16072282693786205, 4547053387304817, 784838818720261] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10440.2.1
    · exact block10446.2.1
    · exact block10447.2.1
    · exact block10448.2.1
    · exact block10449.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([7883180294496262173, 310013188196375278, 15906931478981775, 4470976401181274, 764361788171627] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10440.2.2
    · exact block10446.2.2
    · exact block10447.2.2
    · exact block10448.2.2
    · exact block10449.2.2


theorem block10438 : Check 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    16981698440173706615 16947286813140287381 16915076448508571605 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10813392829247315231, 465408837756116855, 82153849214533146, 14093110489786665, 1397687003467985] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10439.1
    · exact block10450.1
    · exact block10451.1
    · exact block10452.1
    · exact block10453.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10856631145130528405, 461663831727648966, 80657621483578104, 13748884408126224, 1349862345165849] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10439.2.1
    · exact block10450.2.1
    · exact block10451.2.1
    · exact block10452.2.1
    · exact block10453.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([10900353189011373797, 457999021365796991, 79193061189088805, 13413713574387157, 1303674103268846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10439.2.2
    · exact block10450.2.2
    · exact block10451.2.2
    · exact block10452.2.2
    · exact block10453.2.2


theorem block10437 : Check 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    34624420647542281519 34244066197118932189 33874174446310619885 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([16981698440173706615, 1428070316726183359, 227298492589008944, 23203051918808723, 1281136876313390] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10438.1
    · exact block10454.1
    · exact block10455.1
    · exact block10456.1
    · exact block10457.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([16947286813140287381, 1402781235532172749, 222208755165332674, 22552912194771492, 1239136595036931] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10438.2.1
    · exact block10454.2.1
    · exact block10455.2.1
    · exact block10456.2.1
    · exact block10457.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([16915076448508571605, 1378060917133407749, 217247437049269056, 21921748743880434, 1198513234259691] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10438.2.2
    · exact block10454.2.2
    · exact block10455.2.2
    · exact block10456.2.2
    · exact block10457.2.2


theorem block10436 : Check 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    73476004820165763935 72256845266981532037 71068683637173089989 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([34624420647542281519, 3621389543074088187, 382170796899469737, 21973746151580995, 325551599556962] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10437.1
    · exact block10458.1
    · exact block10459.1
    · exact block10460.1
    · exact block10461.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([34244066197118932189, 3545478035055954799, 373264258195879046, 21421580067649158, 320126909318206] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10437.2.1
    · exact block10458.2.1
    · exact block10459.2.1
    · exact block10460.2.1
    · exact block10461.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([33874174446310619885, 3471401967192914354, 364582684106222415, 20883511031010923, 314792611091736] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10437.2.2
    · exact block10458.2.2
    · exact block10459.2.2
    · exact block10460.2.2
    · exact block10461.2.2


theorem block10435 : Check 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    135661752859880793927 133136523948168424029 130672520368995628341 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([73476004820165763935, 6486163712688689512, 415598237996983185, 9860621018595467, 408797105178907] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10436.1
    · exact block10462.1
    · exact block10463.1
    · exact block10464.1
    · exact block10465.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([72256845266981532037, 6349397548250633481, 406986357184308608, 9692520018044200, 416567636312697] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10436.2.1
    · exact block10462.2.1
    · exact block10463.2.1
    · exact block10464.2.1
    · exact block10465.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([71068683637173089989, 6215832132269904785, 398562942818641941, 9527414752045347, 424485871902649] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10436.2.2
    · exact block10462.2.2
    · exact block10463.2.2
    · exact block10464.2.2
    · exact block10465.2.2


theorem block10434 : Check 18 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
    212364287309391282831 208458102862105086565 204645946976573289069 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([135661752859880793927, 8551642386053330181, 318176214330496412, 17098865705709246, 6625157160577356] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10435.1
    · exact block10466.1
    · exact block10467.1
    · exact block10468.1
    · exact block10469.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([133136523948168424029, 8386778275208592273, 314186280649583542, 17891674935664938, 7146773671040083] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10435.2.1
    · exact block10466.2.1
    · exact block10467.2.1
    · exact block10468.2.1
    · exact block10469.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 20 1 (many cos48 48 24 1 start)))
      (fun i => ([130672520368995628341, 8225427278873335197, 310308223161995236, 18726865168131714, 7709458457679915] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10435.2.2
    · exact block10466.2.2
    · exact block10467.2.2
    · exact block10468.2.2
    · exact block10469.2.2


theorem block10267 : Check 19 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
    8044060247581517192223 7957817437826293099304 7875033355748750122058 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([5485763731793367115849, 212364287309391282831, 9582640768833423872, 509700931196318245, 121240091307993341, 27272816892355197] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10268.1
    · exact block10434.1
    · exact block10470.1
    · exact block10471.1
    · exact block10472.1
    · exact block10473.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([5439572528954734780846, 208458102862105086565, 9478437751078070225, 535085173849108196, 133773485468391606, 31802420687020614] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10268.2.1
    · exact block10434.2.1
    · exact block10470.2.1
    · exact block10471.2.1
    · exact block10472.2.1
    · exact block10473.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 20 1 (many cos48 48 24 1 start))
      (fun i => ([5395346715668746515600, 204645946976573289069, 9379909267340057063, 562787741079194919, 147763524820786239, 37084323395935644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10268.2.2
    · exact block10434.2.2
    · exact block10470.2.2
    · exact block10471.2.2
    · exact block10472.2.2
    · exact block10473.2.2


theorem block10481 : Check 12 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    6317904063668479887 6346786518663195871 6375858333396860072 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([4080559569437579511, 253091440592334138, 7854113445516533, 631864592229005, 243411240531395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10482.1
    · exact block10483.1
    · exact block10484.1
    · exact block10485.1
    · exact block10486.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([4098848515777655303, 254377853069015060, 7876631880373323, 626175365398274, 239900094482223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10482.2.1
    · exact block10483.2.1
    · exact block10484.2.1
    · exact block10485.2.1
    · exact block10486.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([4117265416539771784, 255671178877236817, 7899296072836961, 620542079930322, 236439595833524] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10482.2.2
    · exact block10483.2.2
    · exact block10484.2.2
    · exact block10485.2.2
    · exact block10486.2.2


theorem block10480 : Check 13 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    8805494093774346375 8830262668227801335 8855413069807419392 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([6317904063668479887, 235311721866498758, 17978033253570165, 5024878226162577, 801709615686875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10481.1
    · exact block10487.1
    · exact block10488.1
    · exact block10489.1
    · exact block10490.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([6346786518663195871, 235799105298559185, 17771130110426920, 4940082919751112, 780845693365645] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10481.2.1
    · exact block10487.2.1
    · exact block10488.2.1
    · exact block10489.2.1
    · exact block10490.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([6375858333396860072, 236294035938408083, 17567251220837592, 4856875742710830, 760524739777868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10481.2.2
    · exact block10487.2.2
    · exact block10488.2.2
    · exact block10489.2.2
    · exact block10490.2.2


theorem block10479 : Check 14 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    14959905060164038223 14899506872639781567 14841248414461869560 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([8805494093774346375, 448806430894756156, 87490710069985587, 13868127148371119, 1275150550257044] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10480.1
    · exact block10491.1
    · exact block10492.1
    · exact block10493.1
    · exact block10494.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([8830262668227801335, 444244810269960094, 85931296553755647, 13537485065194191, 1233442679746865] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10480.2.1
    · exact block10491.2.1
    · exact block10492.2.1
    · exact block10493.2.1
    · exact block10494.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([8855413069807419392, 439769805254058984, 84404095937409697, 13215281754718666, 1193098998321766] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10480.2.2
    · exact block10491.2.2
    · exact block10492.2.2
    · exact block10493.2.2
    · exact block10494.2.2


theorem block10478 : Check 15 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    32717857550346106687 32319136318683315655 31930209375650432688 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([14959905060164038223, 1464073458836891533, 223280305750851875, 20952147617685197, 1010547356285306] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10479.1
    · exact block10495.1
    · exact block10496.1
    · exact block10497.1
    · exact block10498.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([14899506872639781567, 1438380999472152394, 218502565469198725, 20400711714483682, 981069008879232] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10479.2.1
    · exact block10495.2.1
    · exact block10496.2.1
    · exact block10497.2.1
    · exact block10498.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([14841248414461869560, 1413240111687327956, 213839299910496547, 19864301900071749, 952450564732899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10479.2.2
    · exact block10495.2.2
    · exact block10496.2.2
    · exact block10497.2.2
    · exact block10498.2.2


theorem block10477 : Check 16 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    69996496521756981999 68841722787957736303 67713986749091406112 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([32717857550346106687, 3549607516354016964, 346886254049935934, 17331483954211840, 118828552843644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10478.1
    · exact block10499.1
    · exact block10500.1
    · exact block10501.1
    · exact block10502.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([32319136318683315655, 3479113776684695109, 339398291368919938, 16944850308654195, 117628316615439] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10478.2.1
    · exact block10499.2.1
    · exact block10500.2.1
    · exact block10501.2.1
    · exact block10502.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([31930209375650432688, 3410218560527346232, 332084286581892382, 16566967750045371, 116440203458408] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10478.2.2
    · exact block10499.2.2
    · exact block10500.2.2
    · exact block10501.2.2
    · exact block10502.2.2


theorem block10476 : Check 17 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    126299516557571832183 124058694644404406975 121867993074447610144 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([69996496521756981999, 5985466146562642103, 341246279735659850, 6674231023818933, 987797305979444] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10477.1
    · exact block10503.1
    · exact block10504.1
    · exact block10505.1
    · exact block10506.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([68841722787957736303, 5868876877105356211, 334929334485146705, 6605581801323439, 1017137144871876] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10477.2.1
    · exact block10503.2.1
    · exact block10504.2.1
    · exact block10505.2.1
    · exact block10506.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([67713986749091406112, 5754795937208697088, 328735623760247570, 6538321322984400, 1047348444074053] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10477.2.2
    · exact block10503.2.2
    · exact block10504.2.2
    · exact block10505.2.2
    · exact block10506.2.2


theorem block10475 : Check 18 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    193077585394910678879 189862983166838869879 186727007271541397600 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([126299516557571832183, 7429038332521427562, 262311265763903369, 28042438123597276, 9558361179914532] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10476.1
    · exact block10507.1
    · exact block10508.1
    · exact block10509.1
    · exact block10510.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([124058694644404406975, 7301419856591087342, 261457601306191399, 29701252532468546, 10469197332386070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10476.2.1
    · exact block10507.2.1
    · exact block10508.2.1
    · exact block10509.2.1
    · exact block10510.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([121867993074447610144, 7176340744421633664, 260743838617997416, 31467714110459774, 11466828959629212] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10476.2.2
    · exact block10507.2.2
    · exact block10508.2.2
    · exact block10509.2.2
    · exact block10510.2.2


theorem block10474 : Check 19 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
    283706649422882519063 282256199155551990655 281173223193751855072 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([193077585394910678879, 8546703335215130865, 673036740984819324, 173041024055037049, 35327674553371495] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10475.1
    · exact block10511.1
    · exact block10512.1
    · exact block10513.1
    · exact block10514.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([189862983166838869879, 8529833077042077908, 720598879610345191, 193342263329346136, 42076614699321036] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10475.2.1
    · exact block10511.2.1
    · exact block10512.2.1
    · exact block10513.2.1
    · exact block10514.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 2 (many cos48 48 24 1 start))
      (fun i => ([186727007271541397600, 8521478386377831629, 772890238216352309, 216349541743574734, 50114861137559846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10475.2.2
    · exact block10511.2.2
    · exact block10512.2.2
    · exact block10513.2.2
    · exact block10514.2.2


theorem block9431 : Check 20 6 (many cos48 48 24 1 start)
    821686745750596035751211 855300016882719649120430 895836396856589422999759 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 6 (many cos48 48 24 1 start)
      (fun i => ([704610899732221208621555, 8044060247581517192223, 283706649422882519063, 16939531355700793640, 2907148910886932238, 578135495862501753, 88770488954353486] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9432.1
    · exact block10267.1
    · exact block10474.1
    · exact block10515.1
    · exact block10516.1
    · exact block10517.1
    · exact block10518.1
  · refine merge cos48 48 (charge 2240 4 2) 19 6 (many cos48 48 24 1 start)
      (fun i => ([739059599113449578064234, 7957817437826293099304, 282256199155551990655, 17997424904552868503, 3297237497391812692, 691770784167674322, 117056114980421076] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9432.2.1
    · exact block10267.2.1
    · exact block10474.2.1
    · exact block10515.2.1
    · exact block10516.2.1
    · exact block10517.2.1
    · exact block10518.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 6 (many cos48 48 24 1 start)
      (fun i => ([780323322087094589939111, 7875033355748750122058, 281173223193751855072, 19201715551853256001, 3752386933695946783, 831015945665069040, 154354608335606998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9432.2.2
    · exact block10267.2.2
    · exact block10474.2.2
    · exact block10515.2.2
    · exact block10516.2.2
    · exact block10517.2.2
    · exact block10518.2.2


theorem block10530 : Check 9 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    360271408455023165986 361591231683842892119 363072728391868299709 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([242543695286580629620, 9706908208093641511, 494086489475646725, 10833309932175303, 305533805620229, 127000295519053] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10531.1
    · exact block10532.1
    · exact block10533.1
    · exact block10534.1
    · exact block10535.1
    · exact block10536.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([245115376114162138127, 9601704604898536112, 489227809068122845, 10762272415911045, 307605963363935, 128340238390021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10531.2.1
    · exact block10532.2.1
    · exact block10533.2.1
    · exact block10534.2.1
    · exact block10535.2.1
    · exact block10536.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([247834416093968279785, 9497733118046645526, 484417853725074179, 10691766009901013, 309693368039361, 129694318605237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10531.2.2
    · exact block10532.2.2
    · exact block10533.2.2
    · exact block10534.2.2
    · exact block10535.2.2
    · exact block10536.2.2


theorem block10529 : Check 10 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    484169403532884273236 484388614658952857729 484780923341733553365 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([360271408455023165986, 11145999105508465393, 277917030671271611, 13385717746886552, 2984299550122687, 366294130151555] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10530.1
    · exact block10537.1
    · exact block10538.1
    · exact block10539.1
    · exact block10540.1
    · exact block10541.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([361591231683842892119, 11040501771961680737, 276437914517351472, 13512916872650715, 3023538941157701, 372881552950815] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10530.2.1
    · exact block10537.2.1
    · exact block10538.2.1
    · exact block10539.2.1
    · exact block10540.2.1
    · exact block10541.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([363072728391868299709, 10936068835528233100, 274974198747093500, 13641572457109350, 3063325624123714, 379587443766798] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10530.2.2
    · exact block10537.2.2
    · exact block10538.2.2
    · exact block10539.2.2
    · exact block10540.2.2
    · exact block10541.2.2


theorem block10528 : Check 11 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    608104516510650085082 607889735708477428569 607858473764775013731 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([484169403532884273236, 10385653362855627163, 380621027972516983, 54955742794013879, 5592363648758933, 309053590219873] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10529.1
    · exact block10542.1
    · exact block10543.1
    · exact block10544.1
    · exact block10545.1
    · exact block10546.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([484388614658952857729, 10323021166463346668, 383808898131911184, 55676109116060799, 5680147054745697, 314155185941785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10529.2.1
    · exact block10542.2.1
    · exact block10543.2.1
    · exact block10544.2.1
    · exact block10545.2.1
    · exact block10546.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([484780923341733553365, 10261154919502754599, 387042607293650311, 56406646175837310, 5769329129712101, 319340994498408] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10529.2.2
    · exact block10542.2.2
    · exact block10543.2.2
    · exact block10544.2.2
    · exact block10545.2.2
    · exact block10546.2.2


theorem block10527 : Check 12 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    782228203174018214378 782894603178679310785 783764466020955237635 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([608104516510650085082, 12853529313683165068, 961217450706867755, 85474967710986382, 3759203620893186, 30055990981343] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10528.1
    · exact block10547.1
    · exact block10548.1
    · exact block10549.1
    · exact block10550.1
    · exact block10551.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([607889735708477428569, 12886413316525958576, 972745221103823683, 86569420690789412, 3805063631562487, 30209843787413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10528.2.1
    · exact block10547.2.1
    · exact block10548.2.1
    · exact block10549.2.1
    · exact block10550.2.1
    · exact block10551.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([607858473764775013731, 12920566150403387232, 984424336058124480, 87678332750306662, 3851487828801898, 30364484146487] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10528.2.2
    · exact block10547.2.2
    · exact block10548.2.2
    · exact block10549.2.2
    · exact block10550.2.2
    · exact block10551.2.2


theorem block10552 : Check 12 4 (many cos48 48 13 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    21379195480702563613 21556150045783106268 21735685909921392658 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11495401141828091365, 992736916088913249, 77287524648558178, 2716793361000318, 3814440359988] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10553.1
    · exact block10554.1
    · exact block10555.1
    · exact block10556.1
    · exact block10557.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11557700082568417076, 1004190837867472967, 78208507258905044, 2745560746979089, 3821384865847] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10553.2.1
    · exact block10554.2.1
    · exact block10555.2.1
    · exact block10556.2.1
    · exact block10557.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11621165973383749882, 1015786584115255647, 79140734708957078, 2774636785262238, 3828342014757] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10553.2.2
    · exact block10554.2.2
    · exact block10555.2.2
    · exact block10556.2.2
    · exact block10557.2.2


theorem block10526 : Check 13 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    1057353363676243170196 1060449831306450616425 1063783052981194106303 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([782228203174018214378, 21379195480702563613, 1414854084072662585, 58436321613756348, 726803478608524, 187260153238329] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10527.1
    · exact block10552.1
    · exact block10558.1
    · exact block10559.1
    · exact block10560.1
    · exact block10561.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([782894603178679310785, 21556150045783106268, 1430247368635467574, 58996799008388537, 727157020495469, 184888819088110] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10527.2.1
    · exact block10552.2.1
    · exact block10558.2.1
    · exact block10559.2.1
    · exact block10560.2.1
    · exact block10561.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([783764466020955237635, 21735685909921392658, 1445816475851463327, 59562801469060247, 727539862464980, 182547513887214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10527.2.2
    · exact block10552.2.2
    · exact block10558.2.2
    · exact block10559.2.2
    · exact block10560.2.2
    · exact block10561.2.2


theorem block10563 : Check 12 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    19540054696094461132 19709888081141031665 19881834138742817126 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([10419813515005553820, 942348227114205986, 63628207492123586, 1697657768659332, 3333485449671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10564.1
    · exact block10565.1
    · exact block10566.1
    · exact block10567.1
    · exact block10568.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([10492244277672793105, 952424889181246603, 64308037998063721, 1712454153111612, 3327822822803] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10564.2.1
    · exact block10565.2.1
    · exact block10566.2.1
    · exact block10567.2.1
    · exact block10568.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([10565689758676290582, 962616043139813664, 64995277948562432, 1727381545796165, 3322169815099] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10564.2.2
    · exact block10565.2.2
    · exact block10566.2.2
    · exact block10567.2.2
    · exact block10568.2.2


theorem block10562 : Check 13 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    30416752589128417012 30691165377510944097 30968761987308051662 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([19540054696094461132, 1230617436125713235, 41731377736133076, 787194883412502, 313443880741007] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10563.1
    · exact block10569.1
    · exact block10570.1
    · exact block10571.1
    · exact block10572.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([19709888081141031665, 1242720887046363127, 42066523055366965, 780642368546740, 308318179794036] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10563.2.1
    · exact block10569.2.1
    · exact block10570.2.1
    · exact block10571.2.1
    · exact block10572.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([19881834138742817126, 1254948982194640724, 42404590867493533, 774168419048864, 303276298668769] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10563.2.2
    · exact block10569.2.2
    · exact block10570.2.2
    · exact block10571.2.2
    · exact block10572.2.2


theorem block10525 : Check 14 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    1413184480637025607508 1419385829454652665907 1425860234341597651299 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1057353363676243170196, 30416752589128417012, 1213987449368400137, 32548472572982046, 5829302237918865, 1058472184068401] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10526.1
    · exact block10562.1
    · exact block10573.1
    · exact block10574.1
    · exact block10575.1
    · exact block10576.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1060449831306450616425, 30691165377510944097, 1223626583181128816, 32366970693687539, 5713289130330499, 1026883122687901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10526.2.1
    · exact block10562.2.1
    · exact block10573.2.1
    · exact block10574.2.1
    · exact block10575.2.1
    · exact block10576.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1063783052981194106303, 30968761987308051662, 1233361228236727031, 32190571099610297, 5599838651252809, 996236805778083] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10526.2.2
    · exact block10562.2.2
    · exact block10573.2.2
    · exact block10574.2.2
    · exact block10575.2.2
    · exact block10576.2.2


theorem block10579 : Check 12 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    17011094005181016074 17152893861721310058 17296230999138217455 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([9265214422140144994, 821430078108308049, 47707361951302944, 905228402064832, 30935154816338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10580.1
    · exact block10581.1
    · exact block10582.1
    · exact block10583.1
    · exact block10584.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([9333143967913694426, 829318606553865578, 48147909121315678, 911213035131855, 30775333805961] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10580.2.1
    · exact block10581.2.1
    · exact block10582.2.1
    · exact block10583.2.1
    · exact block10584.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([9401870167424519167, 837287124059586819, 48592597749499983, 917238494790085, 30616338482589] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10580.2.2
    · exact block10581.2.2
    · exact block10582.2.2
    · exact block10583.2.2
    · exact block10584.2.2


theorem block10578 : Check 13 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    25568686210579212826 25781018454515865754 25995541603502196911 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([17011094005181016074, 980912692907548622, 27531260709123804, 1319984653261820, 456306013403640] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10579.1
    · exact block10585.1
    · exact block10586.1
    · exact block10587.1
    · exact block10588.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([17152893861721310058, 989346293100177912, 27687331255658638, 1303162763423240, 447318089236338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10579.2.1
    · exact block10585.2.1
    · exact block10586.2.1
    · exact block10587.2.1
    · exact block10588.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([17296230999138217455, 997856096730056958, 27844806216015928, 1286573941106065, 438507201484215] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10579.2.2
    · exact block10585.2.2
    · exact block10586.2.2
    · exact block10587.2.2
    · exact block10588.2.2


theorem block10577 : Check 14 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    34126887141180371578 34364777373110255426 34605741722533870535 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([25568686210579212826, 924463755700301668, 36651897306896826, 8217649277607226, 1242535796861897] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10578.1
    · exact block10589.1
    · exact block10590.1
    · exact block10591.1
    · exact block10592.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([25781018454515865754, 929824330917059877, 36193647747481412, 8039943054986488, 1202409222424322] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10578.2.1
    · exact block10589.2.1
    · exact block10590.2.1
    · exact block10591.2.1
    · exact block10592.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([25995541603502196911, 935247457654294264, 35744802149385401, 7866498444343600, 1163578499567168] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10578.2.2
    · exact block10589.2.2
    · exact block10590.2.2
    · exact block10591.2.2
    · exact block10592.2.2


theorem block10524 : Check 15 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    1812636582099642202200 1820667636244542998119 1829019893748663010769 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1413184480637025607508, 34126887141180371578, 1146945942442080516, 132884189032405558, 20240463736631632, 1731879112708846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10525.1
    · exact block10577.1
    · exact block10593.1
    · exact block10594.1
    · exact block10595.1
    · exact block10596.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1419385829454652665907, 34364777373110255426, 1140289132508823686, 129947819738143922, 19666609685951899, 1666043890848901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10525.2.1
    · exact block10577.2.1
    · exact block10593.2.1
    · exact block10594.2.1
    · exact block10595.2.1
    · exact block10596.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1425860234341597651299, 34605741722533870535, 1133880951686823675, 127086223360348004, 19110243542727713, 1602711312739055] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10525.2.2
    · exact block10577.2.2
    · exact block10593.2.2
    · exact block10594.2.2
    · exact block10595.2.2
    · exact block10596.2.2


theorem block10600 : Check 12 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    14033317398337820249 14139325938068545411 14246337503712215449 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([7928872777178734577, 662701034077961127, 32799593963750308, 448753750129175, 80373337578479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10601.1
    · exact block10602.1
    · exact block10603.1
    · exact block10604.1
    · exact block10605.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([7984238711151335491, 668267695384610081, 33052634972290917, 450223224943054, 79705081698096] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10601.2.1
    · exact block10602.2.1
    · exact block10603.2.1
    · exact block10604.2.1
    · exact block10605.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([8040166187403083049, 673883523323259217, 33307665319934347, 451702622913442, 79042381962762] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10601.2.2
    · exact block10602.2.2
    · exact block10603.2.2
    · exact block10604.2.2
    · exact block10605.2.2


theorem block10599 : Check 13 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    20347598284699935025 20495018782667504523 20643815398706045657 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([14033317398337820249, 723951163960892413, 18419304639526328, 2222021139302984, 593974179290507] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10600.1
    · exact block10606.1
    · exact block10607.1
    · exact block10608.1
    · exact block10609.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([14139325938068545411, 729196703153230496, 18448070168020161, 2189850708815978, 580644541157499] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10600.2.1
    · exact block10606.2.1
    · exact block10607.2.1
    · exact block10608.2.1
    · exact block10609.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([14246337503712215449, 734483303665049428, 18477809207812110, 2158194376761330, 567614039348849] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10600.2.2
    · exact block10606.2.2
    · exact block10607.2.2
    · exact block10608.2.2
    · exact block10609.2.2


theorem block10598 : Check 14 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    27362642900451384545 27497050143343243803 27633843252748773129 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([20347598284699935025, 689414186626641716, 47510694369386230, 10549157502175619, 1368838612714154] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10599.1
    · exact block10610.1
    · exact block10611.1
    · exact block10612.1
    · exact block10613.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([20495018782667504523, 691173260526992080, 46736546424724578, 10306515781525345, 1322478578600108] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10599.2.1
    · exact block10610.2.1
    · exact block10611.2.1
    · exact block10612.2.1
    · exact block10613.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([20643815398706045657, 692983470167074258, 45978189995059710, 10070016064189242, 1277688673165289] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10599.2.2
    · exact block10610.2.2
    · exact block10611.2.2
    · exact block10612.2.2
    · exact block10613.2.2


theorem block10597 : Check 15 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    41328098207840602665 41242162195754850731 41164471078046628801 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([27362642900451384545, 1146776902849587894, 168454800890998857, 22539033395816268, 1692237158901364] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10598.1
    · exact block10614.1
    · exact block10615.1
    · exact block10616.1
    · exact block10617.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([27497050143343243803, 1133458480069173530, 164627048952094046, 21885527315303552, 1628635182390495] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10598.2.1
    · exact block10614.2.1
    · exact block10615.2.1
    · exact block10616.2.1
    · exact block10617.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([27633843252748773129, 1120488972660834273, 160898652449806658, 21252175209138788, 1567423657711280] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10598.2.2
    · exact block10614.2.2
    · exact block10615.2.2
    · exact block10616.2.2
    · exact block10617.2.2


theorem block10523 : Check 16 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    2369902763318418055890 2373961473351670544573 2378506837081506894571 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1812636582099642202200, 41328098207840602665, 2833410247075921272, 354524307959733982, 28191042245594644, 986288778333940] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10524.1
    · exact block10597.1
    · exact block10618.1
    · exact block10619.1
    · exact block10620.1
    · exact block10621.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1820667636244542998119, 41242162195754850731, 2775152753622157809, 345576630915125518, 27366537477241902, 957860415729162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10524.2.1
    · exact block10597.2.1
    · exact block10618.2.1
    · exact block10619.2.1
    · exact block10620.2.1
    · exact block10621.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([1829019893748663010769, 41164471078046628801, 2718420373908053592, 336878742151499374, 26566877215196179, 930251459993996] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10524.2.2
    · exact block10597.2.2
    · exact block10618.2.2
    · exact block10619.2.2
    · exact block10620.2.2
    · exact block10621.2.2


theorem block10626 : Check 12 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    11074554614117593575 11147606524611379841 11221262189701423705 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([6531697444595863703, 503067110128886566, 21082340979464424, 316176749850721, 139153061766756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10627.1
    · exact block10628.1
    · exact block10629.1
    · exact block10630.1
    · exact block10631.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([6572635500115625793, 506694112494294679, 21213736792032499, 315197443365455, 137632709057630] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10627.2.1
    · exact block10628.2.1
    · exact block10629.2.1
    · exact block10630.2.1
    · exact block10631.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([6613936874463552825, 510348550028014791, 21345981188016455, 314228219490116, 136128967354620] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10627.2.2
    · exact block10628.2.2
    · exact block10629.2.2
    · exact block10630.2.2
    · exact block10631.2.2


theorem block10625 : Check 13 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    15597624123372368039 15690748188943076505 15784708991310967065 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11074554614117593575, 506567208469638541, 14778823031872163, 3267986229294357, 704033087207175] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10626.1
    · exact block10632.1
    · exact block10633.1
    · exact block10634.1
    · exact block10635.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11147606524611379841, 509506033167941244, 14714978913084119, 3217009901256872, 686849264620497] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10626.2.1
    · exact block10632.2.1
    · exact block10633.2.1
    · exact block10634.2.1
    · exact block10635.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11221262189701423705, 512465598879966752, 14652464200509968, 3166922250184615, 670084859478902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10626.2.2
    · exact block10632.2.2
    · exact block10633.2.2
    · exact block10634.2.2
    · exact block10635.2.2


theorem block10624 : Check 14 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    21822792103099929199 21871318401163005537 21921959946467538409 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([15597624123372368039, 540042395544361064, 61885792446457917, 12403247940837972, 1416616409429221] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10625.1
    · exact block10636.1
    · exact block10637.1
    · exact block10638.1
    · exact block10639.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([15690748188943076505, 539034843391369837, 60790540805074556, 12107291361323130, 1367822637802552] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10625.2.1
    · exact block10636.2.1
    · exact block10637.2.1
    · exact block10638.2.1
    · exact block10639.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([15784708991310967065, 538084457441122217, 59718120420400497, 11819032916463081, 1320709513197693] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10625.2.2
    · exact block10636.2.2
    · exact block10637.2.2
    · exact block10638.2.2
    · exact block10639.2.2


theorem block10623 : Check 15 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    37217266861430860847 36982301220661534121 36756554708698774897 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([21822792103099929199, 1232478653365263506, 198304812687782556, 23456453624965533, 1545219431446575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10624.1
    · exact block10640.1
    · exact block10641.1
    · exact block10642.1
    · exact block10643.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([21871318401163005537, 1213400442197815818, 193791986159459355, 22779274985330324, 1489675909900447] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10624.2.1
    · exact block10640.2.1
    · exact block10641.2.1
    · exact block10642.2.1
    · exact block10643.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([21921959946467538409, 1194773787554046987, 189395846443619312, 22122690137434902, 1436128922130015] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10624.2.2
    · exact block10640.2.2
    · exact block10641.2.2
    · exact block10642.2.2
    · exact block10643.2.2


theorem block10622 : Check 16 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    72740657434782048975 71715534949211933281 70720091741961466505 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([37217266861430860847, 3204352080993075381, 376777394432341773, 26094517198360919, 680744292677070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10623.1
    · exact block10644.1
    · exact block10645.1
    · exact block10646.1
    · exact block10647.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([36982301220661534121, 3136284026271814925, 367518714498887964, 25371310248168907, 664402653822725] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10623.2.1
    · exact block10644.2.1
    · exact block10645.2.1
    · exact block10646.2.1
    · exact block10647.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([36756554708698774897, 3069942282046985850, 358509514673618821, 24668599120027660, 648453304941749] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10623.2.2
    · exact block10644.2.2
    · exact block10645.2.2
    · exact block10646.2.2
    · exact block10647.2.2


theorem block10522 : Check 17 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    3384515464999845437360 3371894996771026163463 3360218447945406182109 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([2369902763318418055890, 72740657434782048975, 6219579458466167209, 465129895253634304, 15141431906284496, 38838192709355] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10523.1
    · exact block10622.1
    · exact block10648.1
    · exact block10649.1
    · exact block10650.1
    · exact block10651.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([2373961473351670544573, 71715534949211933281, 6080671892518427790, 454551313468221785, 14824288656676188, 39064265854270] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10523.2.1
    · exact block10622.2.1
    · exact block10648.2.1
    · exact block10649.2.1
    · exact block10650.2.1
    · exact block10651.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([2378506837081506894571, 70720091741961466505, 5945250423915695525, 444228852102840937, 14513887330889952, 39291654947824] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10523.2.2
    · exact block10622.2.2
    · exact block10648.2.2
    · exact block10649.2.2
    · exact block10650.2.2
    · exact block10651.2.2


theorem block10657 : Check 12 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    8549415801680323717 8597519799313542370 8645975301134255421 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([5265577571666920861, 368885948692375543, 13197325501845018, 403732883375661, 193461010131058] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10658.1
    · exact block10659.1
    · exact block10660.1
    · exact block10661.1
    · exact block10662.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([5294186839543597226, 371150612933674305, 13260433906639278, 400690738948010, 190971180929482] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10658.2.1
    · exact block10659.2.1
    · exact block10660.2.1
    · exact block10661.2.1
    · exact block10662.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([5323021172476091085, 373429868642865201, 13323890312410721, 397674927718511, 188513395649567] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10658.2.2
    · exact block10659.2.2
    · exact block10660.2.2
    · exact block10661.2.2
    · exact block10662.2.2


theorem block10656 : Check 13 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    11858758272277775749 11912885836818639146 11967553148345514301 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([8549415801680323717, 349963367855754393, 15115787285357527, 4203787141613383, 770965273200499] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10657.1
    · exact block10663.1
    · exact block10664.1
    · exact block10665.1
    · exact block10666.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([8597519799313542370, 351441083113515102, 14979026608155291, 4135005487407890, 751284900262281] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10657.2.1
    · exact block10663.2.1
    · exact block10664.2.1
    · exact block10665.2.1
    · exact block10666.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([8645975301134255421, 352930083835532333, 14844336575820705, 4067480881236257, 732106906733942] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10657.2.2
    · exact block10663.2.2
    · exact block10664.2.2
    · exact block10665.2.2
    · exact block10666.2.2


theorem block10655 : Check 14 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    17873644663810274605 17860117929108953818 17848676704953472101 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11858758272277775749, 468927644636387804, 75420748602596051, 13476623619241498, 1382207010210204] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10656.1
    · exact block10667.1
    · exact block10668.1
    · exact block10669.1
    · exact block10670.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11912885836818639146, 465938730106733498, 74062804256806672, 13151632103899769, 1335170121768372] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10656.2.1
    · exact block10667.2.1
    · exact block10668.2.1
    · exact block10669.2.1
    · exact block10670.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([11967553148345514301, 463020616765102305, 72733310171874122, 12835107367965560, 1289733911703907] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10656.2.2
    · exact block10667.2.2
    · exact block10668.2.2
    · exact block10669.2.2
    · exact block10670.2.2


theorem block10654 : Check 15 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    34588447152001252733 34252997680294469946 33927339576295356557 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([17873644663810274605, 1346382261305844704, 216285016431058790, 22871120269304418, 1314259673816760] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10655.1
    · exact block10671.1
    · exact block10672.1
    · exact block10673.1
    · exact block10674.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([17860117929108953818, 1323259582462362662, 211461334489663800, 22231281032246729, 1270629418924269] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10655.2.1
    · exact block10671.2.1
    · exact block10672.2.1
    · exact block10673.2.1
    · exact block10674.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([17848676704953472101, 1300658044923901645, 206759124263055868, 21610136509475877, 1228447583381400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10655.2.2
    · exact block10671.2.2
    · exact block10672.2.2
    · exact block10673.2.2
    · exact block10674.2.2


theorem block10653 : Check 16 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    71837308111214759997 70698451173676361074 69589128906540921077 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([34588447152001252733, 3445785619678398157, 373354851659133269, 22375241278271859, 378240066401504] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10654.1
    · exact block10675.1
    · exact block10676.1
    · exact block10677.1
    · exact block10678.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([34252997680294469946, 3373817573504794401, 364631548700809192, 21806641287334738, 371450958087731] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10654.2.1
    · exact block10675.2.1
    · exact block10676.2.1
    · exact block10677.2.1
    · exact block10678.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([33927339576295356557, 3303593932825741498, 356129736719583759, 21252738969616864, 364783708867667] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10654.2.2
    · exact block10675.2.2
    · exact block10676.2.2
    · exact block10677.2.2
    · exact block10678.2.2


theorem block10652 : Check 17 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    132391536445062860173 129975077644630070210 127617904220723889829 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([71837308111214759997, 6278820125196723167, 415966090594121411, 10485891311457599, 308289753047363] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10653.1
    · exact block10679.1
    · exact block10680.1
    · exact block10681.1
    · exact block10682.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([70698451173676361074, 6145940175422348305, 407270470248737973, 10299994477241147, 313372395843415] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10653.2.1
    · exact block10679.2.1
    · exact block10680.2.1
    · exact block10681.2.1
    · exact block10682.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([69589128906540921077, 6016188329976748698, 398767196690087084, 10117479139454279, 318538834022014] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10653.2.2
    · exact block10679.2.2
    · exact block10680.2.2
    · exact block10681.2.2
    · exact block10682.2.2


theorem block10521 : Check 18 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    5071668414870010896690 5028062667422904127883 4986146045772926286159 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([3384515464999845437360, 132391536445062860173, 8403525444965052748, 321287360795510158, 15040262930272478, 5948678839754275] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10522.1
    · exact block10652.1
    · exact block10683.1
    · exact block10684.1
    · exact block10685.1
    · exact block10686.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([3371894996771026163463, 129975077644630070210, 8240134835043932834, 316908033372685527, 15679087090096035, 6391598962419500] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10522.2.1
    · exact block10652.2.1
    · exact block10683.2.1
    · exact block10684.2.1
    · exact block10685.2.1
    · exact block10686.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([3360218447945406182109, 127617904220723889829, 8080245843313210606, 312636736852174442, 16350287728860431, 6867497539687240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10522.2.2
    · exact block10652.2.2
    · exact block10683.2.2
    · exact block10684.2.2
    · exact block10685.2.2
    · exact block10686.2.2


theorem block10693 : Check 12 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    6655455412887147633 6687067803859298767 6718890531191009333 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([4262322268562777017, 270615457189195670, 8581278434530873, 578973616196619, 233228041485781] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10694.1
    · exact block10695.1
    · exact block10696.1
    · exact block10697.1
    · exact block10698.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([4282098307357095279, 272037954971131406, 8609295590473144, 573869127487073, 229934405138153] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10694.2.1
    · exact block10695.2.1
    · exact block10696.2.1
    · exact block10697.2.1
    · exact block10698.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([4302015320771040773, 273468339567392012, 8637477539642618, 568813638353530, 226687281381042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10694.2.2
    · exact block10695.2.2
    · exact block10696.2.2
    · exact block10697.2.2
    · exact block10698.2.2


theorem block10692 : Check 13 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    9245369042050502697 9274504164004752535 9304035888922534685 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([6655455412887147633, 251220696113779634, 17183316111423915, 4846612842657337, 791053913369328] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10693.1
    · exact block10699.1
    · exact block10700.1
    · exact block10701.1
    · exact block10702.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([6687067803859298767, 251852343998123766, 16991279361329015, 4765539349052827, 770602769929801] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10693.2.1
    · exact block10699.2.1
    · exact block10700.2.1
    · exact block10701.2.1
    · exact block10702.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([6718890531191009333, 252491791802790986, 16802041638546187, 4685973074207905, 750680350589751] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10693.2.2
    · exact block10699.2.2
    · exact block10700.2.2
    · exact block10701.2.2
    · exact block10702.2.2


theorem block10691 : Check 14 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    15299860952583782361 15247798781135059535 15197824779208606253 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([9245369042050502697, 445577783626889863, 84637672976737063, 13689843251511294, 1280656626756865] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10692.1
    · exact block10703.1
    · exact block10704.1
    · exact block10705.1
    · exact block10706.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([9274504164004752535, 441331788288529743, 83131948811263858, 13364208190411867, 1238679828659795] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10692.2.1
    · exact block10703.2.1
    · exact block10704.2.1
    · exact block10705.2.1
    · exact block10706.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([9304035888922534685, 437168092413227854, 81657283710609720, 13046877471406732, 1198078927537502] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10692.2.2
    · exact block10703.2.2
    · exact block10704.2.2
    · exact block10705.2.2
    · exact block10706.2.2


theorem block10690 : Check 15 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    32694821977142942337 32311914822986011615 31938613151495304869 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([15299860952583782361, 1428242783858546881, 219970479997361446, 21033225426912220, 1041501255807449] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10691.1
    · exact block10707.1
    · exact block10708.1
    · exact block10709.1
    · exact block10710.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([15247798781135059535, 1403322281402087384, 215254131258676108, 20477124961127021, 1010665104372609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10691.2.1
    · exact block10707.2.1
    · exact block10708.2.1
    · exact block10709.2.1
    · exact block10710.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([15197824779208606253, 1378938503073681398, 210651164001251165, 19936266898890828, 980741931419561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10691.2.2
    · exact block10707.2.2
    · exact block10708.2.2
    · exact block10709.2.2
    · exact block10710.2.2


theorem block10689 : Check 16 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    69537019141109249129 68403411939791011111 67296640181603878941 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([32694821977142942337, 3493179208935624306, 346870169017056939, 17799867812501967, 142729129492679] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10690.1
    · exact block10711.1
    · exact block10712.1
    · exact block10713.1
    · exact block10714.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([32311914822986011615, 3423566225610288242, 339332880433206305, 17397493220028731, 141149905301428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10690.2.1
    · exact block10711.2.1
    · exact block10712.2.1
    · exact block10713.2.1
    · exact block10714.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([31938613151495304869, 3355540475689808520, 331972109575047721, 17004349509949412, 139588154411214] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10690.2.2
    · exact block10711.2.2
    · exact block10712.2.2
    · exact block10713.2.2
    · exact block10714.2.2


theorem block10688 : Check 17 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    125721001325326487081 123495049596768569287 121319330695865997077 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([69537019141109249129, 5953497862100499522, 346659801578711848, 6940819717837529, 878613659584781] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10689.1
    · exact block10715.1
    · exact block10716.1
    · exact block10717.1
    · exact block10718.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([68403411939791011111, 5836702369412716702, 340168120714706320, 6860391131700909, 903205519277737] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10689.2.1
    · exact block10715.2.1
    · exact block10716.2.1
    · exact block10717.2.1
    · exact block10718.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([67296640181603878941, 5722439791291379519, 333804597041147992, 6781440121933665, 928485690103306] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10689.2.2
    · exact block10715.2.2
    · exact block10716.2.2
    · exact block10717.2.2
    · exact block10718.2.2


theorem block10687 : Check 18 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    192687728278438890113 189453912471986029239 186298319944829605221 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([125721001325326487081, 7455755863491439246, 264449070432874475, 25919315261971092, 9030266650551670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10688.1
    · exact block10719.1
    · exact block10720.1
    · exact block10721.1
    · exact block10722.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([123495049596768569287, 7326005581641919286, 263166770728616720, 27405188746580856, 9865605294044812] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10688.2.1
    · exact block10719.2.1
    · exact block10720.2.1
    · exact block10721.2.1
    · exact block10722.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([121319330695865997077, 7198842656807255482, 262012092848586838, 28984572007996931, 10778216367723649] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10688.2.2
    · exact block10719.2.2
    · exact block10720.2.2
    · exact block10721.2.2
    · exact block10722.2.2


theorem block10520 : Check 19 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    7404577857042955252412 7332653999045903464945 7264083636492816725297 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([5071668414870010896690, 192687728278438890113, 8520858416211645638, 637716399683930969, 163710976968320928, 33863518997171166] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10521.1
    · exact block10687.1
    · exact block10723.1
    · exact block10724.1
    · exact block10725.1
    · exact block10726.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([5028062667422904127883, 189453912471986029239, 8492099558292665806, 681016900481270941, 182511619960842814, 40185716751978501] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10521.2.1
    · exact block10687.2.1
    · exact block10723.2.1
    · exact block10724.2.1
    · exact block10725.2.1
    · exact block10726.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([4986146045772926286159, 186298319944829605221, 8471100365063227900, 728542017118013603, 203762392768435214, 47688246192167674] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10521.2.2
    · exact block10687.2.2
    · exact block10723.2.2
    · exact block10724.2.2
    · exact block10725.2.2
    · exact block10726.2.2


theorem block10734 : Check 12 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    5378158756006444372 5399870386376804575 5421719013365318378 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([3552898651785063476, 206180793770623071, 6169938041225339, 739249994844242, 254952576998278] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10735.1
    · exact block10736.1
    · exact block10737.1
    · exact block10738.1
    · exact block10739.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([3567064501189296735, 207126863183351556, 6180542031416870, 732466886832535, 251189411753087] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10735.2.1
    · exact block10736.2.1
    · exact block10737.2.1
    · exact block10738.2.1
    · exact block10739.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([3581324523395428554, 208077567854220423, 6191256657142749, 725752459252183, 247481791789413] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10735.2.2
    · exact block10736.2.2
    · exact block10737.2.2
    · exact block10738.2.2
    · exact block10739.2.2


theorem block10733 : Check 13 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    7573015289030863740 7587641080649254991 7602594771856790546 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([5378158756006444372, 194805171778622415, 19146549084164330, 5141742044388938, 772639709690632] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10734.1
    · exact block10740.1
    · exact block10741.1
    · exact block10742.1
    · exact block10743.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([5399870386376804575, 194979538081626974, 18920966791919834, 5055776849674587, 752895463985739] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10734.2.1
    · exact block10740.2.1
    · exact block10741.2.1
    · exact block10742.2.1
    · exact block10743.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([5421719013365318378, 195160672841164010, 18698627652093219, 4971400619439396, 733655768116385] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10734.2.2
    · exact block10740.2.2
    · exact block10741.2.2
    · exact block10742.2.2
    · exact block10743.2.2


theorem block10732 : Check 14 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    13640910777823621876 13569829010757768175 13500754329295846050 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([7573015289030863740, 438624015534614476, 88260570900259079, 13199964608290931, 1140674715269665] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10733.1
    · exact block10744.1
    · exact block10745.1
    · exact block10746.1
    · exact block10747.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([7587641080649254991, 433772956588809359, 86734984554155495, 12896217448918399, 1105355608307354] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10733.2.1
    · exact block10744.2.1
    · exact block10745.2.1
    · exact block10746.2.1
    · exact block10747.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([7602594771856790546, 429008363997069172, 85239882142006366, 12599918514644533, 1071130099107768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10733.2.2
    · exact block10744.2.2
    · exact block10745.2.2
    · exact block10746.2.2
    · exact block10747.2.2


theorem block10731 : Check 15 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    30887159731530509956 30501523212947417351 30124618949368109354 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([13640910777823621876, 1446108473392073739, 211408042397710003, 18474775198941583, 774708916195465] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10732.1
    · exact block10748.1
    · exact block10749.1
    · exact block10750.1
    · exact block10751.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([13569829010757768175, 1421517043244702483, 207115522286072640, 18022098470249989, 754885644892894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10732.2.1
    · exact block10748.2.1
    · exact block10749.2.1
    · exact block10750.2.1
    · exact block10751.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([13500754329295846050, 1397428375695879263, 202920053895385078, 17580850225771211, 735569611956786] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10732.2.2
    · exact block10748.2.2
    · exact block10749.2.2
    · exact block10750.2.2
    · exact block10751.2.2


theorem block10730 : Check 16 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    65499377646156865348 64457969420517976951 63439191228955357034 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([30887159731530509956, 3355497455276519097, 305956434269214723, 13281130666696821, 17979288671937] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10731.1
    · exact block10752.1
    · exact block10753.1
    · exact block10754.1
    · exact block10755.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([30501523212947417351, 3292810123843879341, 299876827357921875, 13019838290720725, 17908432896042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10731.2.1
    · exact block10752.2.1
    · exact block10753.2.1
    · exact block10754.2.1
    · exact block10755.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([30124618949368109354, 3231451147288416580, 293926552431261240, 12763763663371219, 17837856360392] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10731.2.2
    · exact block10752.2.2
    · exact block10753.2.2
    · exact block10754.2.2
    · exact block10755.2.2


theorem block10729 : Check 17 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    115111468474220953156 113196349488244463935 111320982633157845898 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([65499377646156865348, 5355203798350599589, 273719896801846565, 5421822536810771, 1730287302314304] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10730.1
    · exact block10756.1
    · exact block10757.1
    · exact block10758.1
    · exact block10759.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([64457969420517976951, 5259214441433502015, 269246458530368360, 5436608088921204, 1798629542759481] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10730.2.1
    · exact block10756.2.1
    · exact block10757.2.1
    · exact block10758.2.1
    · exact block10759.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([63439191228955357034, 5165119601082373590, 264851000425672302, 5452995221757081, 1869671139446144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10730.2.2
    · exact block10756.2.2
    · exact block10757.2.2
    · exact block10758.2.2
    · exact block10759.2.2


theorem block10728 : Check 18 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    172943076577330740996 170451474054689022855 168030088825072412722 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([115111468474220953156, 6323540595929605354, 237067166214818234, 42234629947556563, 12635199262218586] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10729.1
    · exact block10760.1
    · exact block10761.1
    · exact block10762.1
    · exact block10763.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([113196349488244463935, 6229656530978754705, 239578097875621262, 45110445173483190, 14028982753009307] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10729.2.1
    · exact block10760.2.1
    · exact block10761.2.1
    · exact block10762.2.1
    · exact block10763.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([111320982633157845898, 6137651998044169354, 242340244735764811, 48203128478646588, 15576513911635357] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10729.2.2
    · exact block10760.2.2
    · exact block10761.2.2
    · exact block10762.2.2
    · exact block10763.2.2


theorem block10727 : Check 19 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
    265618177509666950732 266694341319449809319 268324963649229676930 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([172943076577330740996, 7895927263743266526, 896076423798496861, 228377930663415912, 43359679374802730] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10728.1
    · exact block10764.1
    · exact block10765.1
    · exact block10766.1
    · exact block10767.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([170451474054689022855, 7976859879712003171, 972011176320070453, 258054664516450319, 52623170678541251] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10728.2.1
    · exact block10764.2.1
    · exact block10765.2.1
    · exact block10766.2.1
    · exact block10767.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 1 (many cos48 48 21 1 (many cos48 48 24 1 start)))
      (fun i => ([168030088825072412722, 8071840478179496245, 1056240934531062435, 292141146856612364, 63865741910262510] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10728.2.2
    · exact block10764.2.2
    · exact block10765.2.2
    · exact block10766.2.2
    · exact block10767.2.2


theorem block10519 : Check 20 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
    11221207722545102999548 11284335117628164556335 11377563694110015847693 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([7404577857042955252412, 265618177509666950732, 19889364351731577219, 3801479384474053102, 717148064700157891, 105728762571195988] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10520.1
    · exact block10727.1
    · exact block10768.1
    · exact block10769.1
    · exact block10770.1
    · exact block10771.1
  · refine merge cos48 48 (charge 2240 4 2) 19 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([7332653999045903464945, 266694341319449809319, 21544595069962971065, 4357802994743848901, 871937060504254978, 142959317793620165] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10520.2.1
    · exact block10727.2.1
    · exact block10768.2.1
    · exact block10769.2.1
    · exact block10770.2.1
    · exact block10771.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 5 (many cos48 48 21 1 (many cos48 48 24 1 start))
      (fun i => ([7264083636492816725297, 268324963649229676930, 23439250181167085085, 5015799914332760976, 1065135271482186024, 193299969156974678] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10520.2.2
    · exact block10727.2.2
    · exact block10768.2.2
    · exact block10769.2.2
    · exact block10770.2.2
    · exact block10771.2.2


theorem block10780 : Check 12 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    4589802634083937996 4605998435967639193 4622294410456720134 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([3097279394399487532, 167702912326050877, 4995379559650847, 838401661631211, 261373654514023] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10781.1
    · exact block10782.1
    · exact block10783.1
    · exact block10784.1
    · exact block10785.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([3108192724911653545, 168395476157558133, 4997565886331249, 830651118652655, 257467795417853] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10781.2.1
    · exact block10782.2.1
    · exact block10783.2.1
    · exact block10784.2.1
    · exact block10785.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([3119175515673251750, 169091148972654487, 4999850277035345, 822980359116156, 253620303854201] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10781.2.2
    · exact block10782.2.2
    · exact block10783.2.2
    · exact block10784.2.2
    · exact block10785.2.2


theorem block10779 : Check 13 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    6564960580171518796 6572032862818017025 6579393285925036830 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([4589802634083937996, 164291006599808880, 20172416083277842, 5155594889807811, 732054426036975] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10780.1
    · exact block10786.1
    · exact block10787.1
    · exact block10788.1
    · exact block10789.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([4605998435967639193, 164239273556387750, 19934715296408525, 5070801482755867, 713838989830218] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10780.2.1
    · exact block10786.2.1
    · exact block10787.2.1
    · exact block10788.2.1
    · exact block10789.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([4622294410456720134, 164193933737931131, 19700365824969876, 4987543654423279, 696076801502856] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10780.2.2
    · exact block10786.2.2
    · exact block10787.2.2
    · exact block10788.2.2
    · exact block10789.2.2


theorem block10778 : Check 14 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    12511987871610158580 12435369226740671441 12360593503160324022 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([6564960580171518796, 430246998456909214, 87284881411113339, 12321498613453588, 995387142883195] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10779.1
    · exact block10790.1
    · exact block10791.1
    · exact block10792.1
    · exact block10793.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([6572032862818017025, 425287343734434059, 85831775417204465, 12050310655157971, 966566441826232] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10779.2.1
    · exact block10790.2.1
    · exact block10791.2.1
    · exact block10792.2.1
    · exact block10793.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([6579393285925036830, 420411405868296195, 84406548417654664, 11785453896824859, 938580222925638] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10779.2.2
    · exact block10790.2.2
    · exact block10791.2.2
    · exact block10792.2.2
    · exact block10793.2.2


theorem block10777 : Check 15 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    28974105009795254148 28613009022998838473 28259459528014535278 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([12511987871610158580, 1405723921120116524, 195882636359417016, 15821950303738248, 552505429908191] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10778.1
    · exact block10794.1
    · exact block10795.1
    · exact block10796.1
    · exact block10797.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([12435369226740671441, 1382825814502044628, 192144508304543903, 15466137656746972, 540542244803327] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10778.2.1
    · exact block10794.2.1
    · exact block10795.2.1
    · exact block10796.2.1
    · exact block10797.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([12360593503160324022, 1360370431467564187, 188485340712031546, 15118530828833946, 528838093890899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10778.2.2
    · exact block10794.2.2
    · exact block10795.2.2
    · exact block10796.2.2
    · exact block10797.2.2


theorem block10776 : Check 16 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    60404404637102648132 59492506989967171753 58598904242573827470 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([28974105009795254148, 3105078519033058708, 261816939406905706, 9560309062394367, 8439955035477] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10777.1
    · exact block10798.1
    · exact block10799.1
    · exact block10800.1
    · exact block10801.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([28613009022998838473, 3051054286514194403, 257091665288221285, 9397759462326652, 8462821438397] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10777.2.1
    · exact block10798.2.1
    · exact block10799.2.1
    · exact block10800.2.1
    · exact block10801.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([28259459528014535278, 2998089782121068084, 252457260275944746, 9238013717855625, 8485749793351] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10777.2.2
    · exact block10798.2.2
    · exact block10799.2.2
    · exact block10800.2.2
    · exact block10801.2.2


theorem block10775 : Check 17 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    103041141445475808980 101457279832362090433 99903995592415516862 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([60404404637102648132, 4664482884756141810, 211794386598912874, 6058287774577583, 2746452697727171] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10776.1
    · exact block10802.1
    · exact block10803.1
    · exact block10804.1
    · exact block10805.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([59492506989967171753, 4588438568665639499, 208881871581780122, 6186199852818885, 2883811238554715] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10776.2.1
    · exact block10802.2.1
    · exact block10803.2.1
    · exact block10804.2.1
    · exact block10805.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([58598904242573827470, 4513757418276230390, 206016124651144382, 6318636874041852, 3028039502190115] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10776.2.2
    · exact block10802.2.2
    · exact block10803.2.2
    · exact block10804.2.2
    · exact block10805.2.2


theorem block10774 : Check 18 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    153457631136898273860 151738983272437943497 150092988283023129326 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([103041141445475808980, 5284855791649603373, 245627497917501865, 61898707310158045, 16364048392533481] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10775.1
    · exact block10806.1
    · exact block10807.1
    · exact block10808.1
    · exact block10809.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([101457279832362090433, 5223453621349514165, 252752697496143248, 66658706717948263, 18433194649872336] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10775.2.1
    · exact block10806.2.1
    · exact block10807.2.1
    · exact block10808.2.1
    · exact block10809.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([99903995592415516862, 5163612216887775422, 260387491742871480, 71830361868853216, 20763973367074416] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10775.2.2
    · exact block10806.2.2
    · exact block10807.2.2
    · exact block10808.2.2
    · exact block10809.2.2


theorem block10773 : Check 19 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    255211971173956841996 259554501808268302033 264777312206724773886 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([153457631136898273860, 7772675049616040451, 1218570274230661750, 296337650818137126, 52778014525873406] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10774.1
    · exact block10810.1
    · exact block10811.1
    · exact block10812.1
    · exact block10813.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([151738983272437943497, 7983317786952320802, 1335762855161304953, 338912014619454899, 65342703032369780] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10774.2.1
    · exact block10810.2.1
    · exact block10811.2.1
    · exact block10812.2.1
    · exact block10813.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([150092988283023129326, 8218464395217658484, 1467077238160057630, 388511782367188916, 80898625648059266] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10774.2.2
    · exact block10810.2.2
    · exact block10811.2.2
    · exact block10812.2.2
    · exact block10813.2.2


theorem block10772 : Check 20 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
    599719525198687234556 650221801901506280337 710566814203779588214 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([255211971173956841996, 24508725324206600820, 4925546488986570398, 881809940608628514, 125419849745236500] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10773.1
    · exact block10814.1
    · exact block10815.1
    · exact block10816.1
    · exact block10817.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([259554501808268302033, 26997930043911370672, 5708177055348792196, 1090654318258376928, 174167014331746158] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10773.2.1
    · exact block10814.2.1
    · exact block10815.2.1
    · exact block10816.2.1
    · exact block10817.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 21 2 (many cos48 48 24 1 start))
      (fun i => ([264777312206724773886, 29872153000941164893, 6647292810348657880, 1356483664716646376, 241860829389063877] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10773.2.2
    · exact block10814.2.2
    · exact block10815.2.2
    · exact block10816.2.2
    · exact block10817.2.2


theorem block10818 : Check 20 3 (many cos48 48 21 3 (many cos48 48 24 1 start))
    83174962442046349161 97212556333722885961 114508243985360920945 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 3 (many cos48 48 24 1 start))
      (fun i => ([31172394910075778757, 6317525745941331718, 1075936303571166598, 148272176683572615] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10819.1
    · exact block10820.1
    · exact block10821.1
    · exact block10822.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 3 (many cos48 48 24 1 start))
      (fun i => ([34821571261505403353, 7405299536398054540, 1355380765682241208, 211827333205282609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10819.2.1
    · exact block10820.2.1
    · exact block10821.2.1
    · exact block10822.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 3 (many cos48 48 24 1 start))
      (fun i => ([39079791559079860669, 8730724309933476366, 1718592431399938664, 302624673735117264] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10819.2.2
    · exact block10820.2.2
    · exact block10821.2.2
    · exact block10822.2.2


theorem block9430 : Check 21 6 (many cos48 48 24 1 start)
    1009372944642653039634987 1049958608709439219295694 1099241318857408191706547 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 6 (many cos48 48 24 1 start)
      (fun i => ([821686745750596035751211, 11221207722545102999548, 599719525198687234556, 83174962442046349161, 13935635399037714736, 1981980049692699292, 241375836829189834] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9431.1
    · exact block10519.1
    · exact block10772.1
    · exact block10818.1
    · exact block10823.1
    · exact block10824.1
    · exact block10825.1
  · refine merge cos48 48 (charge 2240 4 2) 20 6 (many cos48 48 24 1 start)
      (fun i => ([855300016882719649120430, 11284335117628164556335, 650221801901506280337, 97212556333722885961, 17246591655085282675, 2686224571757219010, 379940198401609896] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9431.2.1
    · exact block10519.2.1
    · exact block10772.2.1
    · exact block10818.2.1
    · exact block10823.2.1
    · exact block10824.2.1
    · exact block10825.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 6 (many cos48 48 24 1 start)
      (fun i => ([895836396856589422999759, 11377563694110015847693, 710566814203779588214, 114508243985360920945, 21559082769795071668, 3679035349419061342, 598048902730920507] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9431.2.2
    · exact block10519.2.2
    · exact block10772.2.2
    · exact block10818.2.2
    · exact block10823.2.2
    · exact block10824.2.2
    · exact block10825.2.2


theorem block10838 : Check 9 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    343140762687193759417 344381344892715543103 345769303046159177374 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([231543169344296988641, 9219649650362378488, 464323202768159219, 9994880581028702, 307461055206677, 124418676493338] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10839.1
    · exact block10840.1
    · exact block10841.1
    · exact block10842.1
    · exact block10843.1
    · exact block10844.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([233939439371910965241, 9122297967796535383, 459889172853167604, 9932161230523633, 309538217905745, 125717901192801] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10839.2.1
    · exact block10840.2.1
    · exact block10841.2.1
    · exact block10842.2.1
    · exact block10843.2.1
    · exact block10844.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([236470211812720397046, 9026057023782756712, 455498343432411743, 9869897898114338, 311630553673866, 127030692865224] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10839.2.2
    · exact block10840.2.2
    · exact block10841.2.2
    · exact block10842.2.2
    · exact block10843.2.2
    · exact block10844.2.2


theorem block10837 : Check 10 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    460023308530468249855 460256613591794042957 460647501620845134728 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([343140762687193759417, 10518875822487338323, 260220222916827657, 13052600360422171, 2871121357165403, 346280135031094] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10838.1
    · exact block10845.1
    · exact block10846.1
    · exact block10847.1
    · exact block10848.1
    · exact block10849.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([344381344892715543103, 10422092018513976275, 258911079907741206, 13174862024261803, 2908021002134769, 352333609917597] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10838.2.1
    · exact block10845.2.1
    · exact block10846.2.1
    · exact block10847.2.1
    · exact block10848.2.1
    · exact block10849.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([345769303046159177374, 10326259070349236369, 257615575980915946, 13298490240035611, 2945422996125106, 358492908253077] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10838.2.2
    · exact block10845.2.2
    · exact block10846.2.2
    · exact block10847.2.2
    · exact block10848.2.2
    · exact block10849.2.2


theorem block10836 : Check 11 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    577133463746297832309 576980467077293142733 576994400102866511326 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([460023308530468249855, 9793530244476133875, 364227919744865335, 52245992787225637, 5213940375800303, 279416507236097] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10837.1
    · exact block10850.1
    · exact block10851.1
    · exact block10852.1
    · exact block10853.1
    · exact block10854.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([460256613591794042957, 9736896775173352788, 367239480201605913, 52909984616281728, 5292826799993597, 283800387478418] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10837.2.1
    · exact block10850.2.1
    · exact block10851.2.1
    · exact block10852.2.1
    · exact block10853.2.1
    · exact block10854.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([460647501620845134728, 9680948523533622511, 370292777021734468, 53583052203275070, 5372923650135364, 288253048216814] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10837.2.2
    · exact block10850.2.2
    · exact block10851.2.2
    · exact block10852.2.2
    · exact block10853.2.2
    · exact block10854.2.2


theorem block10835 : Check 12 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    741627347297853135917 742286659949821710377 743130553059032698324 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([577133463746297832309, 12169693238189528328, 905573504215627033, 78840397235014874, 3326516286829394, 20559977731174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10836.1
    · exact block10855.1
    · exact block10856.1
    · exact block10857.1
    · exact block10858.1
    · exact block10859.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([576980467077293142733, 12200973035531827434, 916051241656058289, 79807084252600943, 3364817590855548, 20646984107577] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10836.2.1
    · exact block10855.2.1
    · exact block10856.2.1
    · exact block10857.2.1
    · exact block10858.2.1
    · exact block10859.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([576994400102866511326, 12233386852582733211, 926661415937214039, 80785989587251946, 3403564079904573, 20734358680369] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10836.2.2
    · exact block10855.2.2
    · exact block10856.2.2
    · exact block10857.2.2
    · exact block10858.2.2
    · exact block10859.2.2


theorem block10860 : Check 12 4 (many cos48 48 13 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    20057173903966385521 20216886242617167716 20378841607385880246 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10867146625758351865, 927813575474733866, 70512448935925143, 2350083400707305, 1076945332846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10861.1
    · exact block10862.1
    · exact block10863.1
    · exact block10864.1
    · exact block10865.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10924559984233184124, 938104387462533648, 71313550264931425, 2373397016821567, 1077986691879] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10861.2.1
    · exact block10862.2.1
    · exact block10863.2.1
    · exact block10864.2.1
    · exact block10865.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10983006667474233478, 948517513490982887, 72123971697299105, 2396945211989981, 1079029057860] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10861.2.2
    · exact block10862.2.2
    · exact block10863.2.2
    · exact block10864.2.2
    · exact block10865.2.2


theorem block10834 : Check 13 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    998320430077439959623 1001153594401641508585 1004200005594176387304 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([741627347297853135917, 20057173903966385521, 1298407764133703064, 51564825461283237, 666077237519454, 205029958457208] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10835.1
    · exact block10860.1
    · exact block10866.1
    · exact block10867.1
    · exact block10868.1
    · exact block10869.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([742286659949821710377, 20216886242617167716, 1311899992673234095, 52029989342091114, 664989040865526, 202314002569564] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10835.2.1
    · exact block10860.2.1
    · exact block10866.2.1
    · exact block10867.2.1
    · exact block10868.2.1
    · exact block10869.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([743130553059032698324, 20378841607385880246, 1325539361277360503, 52499490336885083, 663931180918471, 199634023943190] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10835.2.2
    · exact block10860.2.2
    · exact block10866.2.2
    · exact block10867.2.2
    · exact block10868.2.2
    · exact block10869.2.2


theorem block10871 : Check 12 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    18204035045663661875 18355454501766634814 18508683651775477442 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([9806819663333547099, 872154270848967558, 57262780662132429, 1423738482520145, 7178012909461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10872.1
    · exact block10873.1
    · exact block10874.1
    · exact block10875.1
    · exact block10876.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([9872509195782491758, 881083919914260008, 57842990981800660, 1435237533840957, 7160126496033] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10872.2.1
    · exact block10873.2.1
    · exact block10874.2.1
    · exact block10875.2.1
    · exact block10876.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([9939085242242936938, 890110601794073294, 58429197049923083, 1446830919604970, 7142284652570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10872.2.2
    · exact block10873.2.2
    · exact block10874.2.2
    · exact block10875.2.2
    · exact block10876.2.2


theorem block10870 : Check 13 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    28041343956604141883 28282417307954755638 28526177379682158074 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([18204035045663661875, 1116757592127251372, 36299558418626439, 835984415194316, 331704411826024] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10871.1
    · exact block10877.1
    · exact block10878.1
    · exact block10879.1
    · exact block10880.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([18355454501766634814, 1127202398729203828, 36567993775718043, 827929854183325, 326125650211923] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10871.2.1
    · exact block10877.2.1
    · exact block10878.2.1
    · exact block10879.2.1
    · exact block10880.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([18508683651775477442, 1137749536666762733, 36838670882848318, 819971310832821, 320640714848054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10871.2.2
    · exact block10877.2.2
    · exact block10878.2.2
    · exact block10879.2.2
    · exact block10880.2.2


theorem block10833 : Check 14 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    1325219431239964065589 1330753480176499177309 1336531437910337333836 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([998320430077439959623, 28041343956604141883, 1086550839988868870, 31308810036689943, 6066496691901664, 1046983082518868] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10834.1
    · exact block10870.1
    · exact block10881.1
    · exact block10882.1
    · exact block10883.1
    · exact block10884.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1001153594401641508585, 28282417307954755638, 1094523734367336497, 31081994417025650, 5946185337177261, 1015904383763112] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10834.2.1
    · exact block10870.2.1
    · exact block10881.2.1
    · exact block10882.2.1
    · exact block10883.2.1
    · exact block10884.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1004200005594176387304, 28526177379682158074, 1102574723848250302, 30860546535731231, 5828523741216680, 985748226672526] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10834.2.2
    · exact block10870.2.2
    · exact block10881.2.2
    · exact block10882.2.2
    · exact block10883.2.2
    · exact block10884.2.2


theorem block10887 : Check 12 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    15710530237811491333 15835223064840458529 15961211225323773673 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([8660078394782356597, 751613765997377748, 42224205246575042, 735026602126531, 39996116516422] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10888.1
    · exact block10889.1
    · exact block10890.1
    · exact block10891.1
    · exact block10892.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([8720780295275890769, 758493530372871842, 42591623523282532, 739355690729585, 39761244966596] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10888.2.1
    · exact block10889.2.1
    · exact block10890.2.1
    · exact block10891.2.1
    · exact block10892.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([8782167066911019489, 765439725529162168, 42962297061191217, 743711895881214, 39527752666799] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10888.2.2
    · exact block10889.2.2
    · exact block10890.2.2
    · exact block10891.2.2
    · exact block10892.2.2


theorem block10886 : Check 13 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    23366288382772063973 23550074504212934569 23735683923437071697 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([15710530237811491333, 878676566395159512, 23843852070487940, 1454694741020754, 471433274682616] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10887.1
    · exact block10893.1
    · exact block10894.1
    · exact block10895.1
    · exact block10896.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([15835223064840458529, 885816479323959229, 23957660068743086, 1435744466690130, 461996262305249] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10887.2.1
    · exact block10893.2.1
    · exact block10894.2.1
    · exact block10895.2.1
    · exact block10896.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([15961211225323773673, 893017584199650235, 24072585773140412, 1417062357642251, 452748157260889] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10887.2.2
    · exact block10893.2.2
    · exact block10894.2.2
    · exact block10895.2.2
    · exact block10896.2.2


theorem block10885 : Check 14 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    31139961345913010861 31338543000031233137 31539768875372218097 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([23366288382772063973, 824333248023816884, 37115962801935309, 8400085506330323, 1213820968837129] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10886.1
    · exact block10897.1
    · exact block10898.1
    · exact block10899.1
    · exact block10900.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([23550074504212934569, 828476535678898765, 36617807221922318, 8219616198984674, 1175069918341453] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10886.2.1
    · exact block10897.2.1
    · exact block10898.2.1
    · exact block10899.2.1
    · exact block10900.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([23735683923437071697, 832673112553980655, 36129545777130251, 8043439282000087, 1137555989260772] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10886.2.2
    · exact block10897.2.2
    · exact block10898.2.2
    · exact block10899.2.2
    · exact block10900.2.2


theorem block10832 : Check 15 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    1692440303845410247591 1699372862689454800895 1706592795138905306846 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1325219431239964065589, 31139961345913010861, 1086237705587193114, 134327835622323451, 19677026152944893, 1605061900215041] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10833.1
    · exact block10885.1
    · exact block10901.1
    · exact block10902.1
    · exact block10903.1
    · exact block10904.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1330753480176499177309, 31338543000031233137, 1078526189717240249, 131410784209610554, 19132014789402543, 1546281376019828] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10833.2.1
    · exact block10885.2.1
    · exact block10901.2.1
    · exact block10902.2.1
    · exact block10903.2.1
    · exact block10904.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1336531437910337333836, 31539768875372218097, 1071060735973800337, 128566449680563035, 18603176864008723, 1489653510251185] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10833.2.2
    · exact block10885.2.2
    · exact block10901.2.2
    · exact block10902.2.2
    · exact block10903.2.2
    · exact block10904.2.2


theorem block10908 : Check 12 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    12836445856358877888 12928257486914443933 13020899565175340503 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([7349999462519274840, 598691688299319251, 28476656778929788, 374860295441036, 92349706038811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10909.1
    · exact block10910.1
    · exact block10911.1
    · exact block10912.1
    · exact block10913.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([7398719752133482933, 603461003350422121, 28681982372591388, 375553145832755, 91526898046410] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10909.2.1
    · exact block10910.2.1
    · exact block10911.2.1
    · exact block10912.2.1
    · exact block10913.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([7447914458721800431, 608270244123706265, 28888819345751606, 376253325920484, 90711421024745] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10909.2.2
    · exact block10910.2.2
    · exact block10911.2.2
    · exact block10912.2.2
    · exact block10913.2.2


theorem block10907 : Check 13 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    18435250909972426224 18560458356854263925 18686800044266461279 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([12836445856358877888, 639740692350559967, 16434438565637463, 2400580394222591, 602151038665411] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10908.1
    · exact block10914.1
    · exact block10915.1
    · exact block10916.1
    · exact block10917.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([12928257486914443933, 644075142537320050, 16436726082215347, 2365673858265687, 588546262724330] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10908.2.1
    · exact block10914.2.1
    · exact block10915.2.1
    · exact block10916.2.1
    · exact block10917.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([13020899565175340503, 648441881050416252, 16439953397820359, 2331330226620325, 575248868015734] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10908.2.2
    · exact block10914.2.2
    · exact block10915.2.2
    · exact block10916.2.2
    · exact block10917.2.2


theorem block10906 : Check 14 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    24929836596116281552 25034645933053363501 25141577452696971975 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([18435250909972426224, 619676815689909105, 49029442253903257, 10604653188989771, 1319727780201978] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10907.1
    · exact block10918.1
    · exact block10919.1
    · exact block10920.1
    · exact block10921.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([18560458356854263925, 620603164772293460, 48221798385435375, 10363308529243345, 1275826489657241] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10907.2.1
    · exact block10918.2.1
    · exact block10919.2.1
    · exact block10920.2.1
    · exact block10921.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([18686800044266461279, 621577269832694356, 47430388620571555, 10127992292999568, 1233385593703272] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10907.2.2
    · exact block10918.2.2
    · exact block10919.2.2
    · exact block10920.2.2
    · exact block10921.2.2


theorem block10905 : Check 15 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    38603103776377980680 38486473428160425157 38377597769176190871 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([24929836596116281552, 1114732757456068451, 168304940640835586, 21607998264167857, 1539412548732877] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10906.1
    · exact block10922.1
    · exact block10923.1
    · exact block10924.1
    · exact block10925.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([25034645933053363501, 1100805517701956597, 164569001386406878, 20999388792587026, 1484179928428686] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10906.2.1
    · exact block10922.2.1
    · exact block10923.2.1
    · exact block10924.2.1
    · exact block10925.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([25141577452696971975, 1087222167602192479, 160927569228134203, 20408951568000462, 1430929000652713] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10906.2.2
    · exact block10922.2.2
    · exact block10923.2.2
    · exact block10924.2.2
    · exact block10925.2.2


theorem block10831 : Check 16 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    2219090368246900820999 2221885709690971417297 2225122077989199238092 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1692440303845410247591, 38603103776377980680, 2784425315894441204, 339692221892543873, 25522796642211252, 775391223522139] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10832.1
    · exact block10905.1
    · exact block10926.1
    · exact block10927.1
    · exact block10928.1
    · exact block10929.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1699372862689454800895, 38486473428160425157, 2728063212709375520, 331450856675384656, 24816729220317906, 755541871285596] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10832.2.1
    · exact block10905.2.1
    · exact block10926.2.1
    · exact block10927.2.1
    · exact block10928.2.1
    · exact block10929.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([1706592795138905306846, 38377597769176190871, 2673122503520096835, 323429859686657144, 24130722776747967, 736200645491883] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10832.2.2
    · exact block10905.2.2
    · exact block10926.2.2
    · exact block10927.2.2
    · exact block10928.2.2
    · exact block10929.2.2


theorem block10934 : Check 12 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    10037099649840034903 10099370930176715682 10162133873742969368 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6005571699772390223, 448499168518167756, 17958135801163995, 316179003965696, 151350910466530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10935.1
    · exact block10936.1
    · exact block10937.1
    · exact block10938.1
    · exact block10939.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6041036720225286194, 451550102191507535, 18061244130390761, 314672046471658, 149626737681118] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10935.2.1
    · exact block10936.2.1
    · exact block10937.2.1
    · exact block10938.2.1
    · exact block10939.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6076803558715715656, 454622807640353109, 18164975227279881, 313177910813067, 147922206480847] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10935.2.2
    · exact block10936.2.2
    · exact block10937.2.2
    · exact block10938.2.2
    · exact block10939.2.2


theorem block10933 : Check 13 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    14038973222330881975 14116040923789971722 14193801222422776672 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10037099649840034903, 442632729582489135, 14145466317007585, 3440220827153338, 702092359615321] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10934.1
    · exact block10940.1
    · exact block10941.1
    · exact block10942.1
    · exact block10943.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10099370930176715682, 444978042877738446, 14063155274346653, 3386570500379078, 684979249681144] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10934.2.1
    · exact block10940.2.1
    · exact block10941.2.1
    · exact block10942.2.1
    · exact block10943.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10162133873742969368, 447339608274986436, 13982273555966931, 3333855779390608, 668283262263126] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10934.2.2
    · exact block10940.2.2
    · exact block10941.2.2
    · exact block10942.2.2
    · exact block10943.2.2


theorem block10932 : Check 14 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    19957886943111186279 19985858376447963650 20015784659413550432 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([14038973222330881975, 497368245537481856, 63573893429793344, 12270520470661260, 1346103694015555] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10933.1
    · exact block10944.1
    · exact block10945.1
    · exact block10946.1
    · exact block10947.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([14116040923789971722, 495816090449101090, 62460017109301199, 11982316279793673, 1300887343034806] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10933.2.1
    · exact block10944.2.1
    · exact block10945.2.1
    · exact block10946.2.1
    · exact block10947.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([14193801222422776672, 494320704007480530, 61368990212927150, 11701468827529178, 1257189833734014] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10933.2.2
    · exact block10944.2.2
    · exact block10945.2.2
    · exact block10946.2.2
    · exact block10947.2.2


theorem block10931 : Check 15 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    35105056955307228447 34855443975469131594 34614483187200028096 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([19957886943111186279, 1216134887018934529, 195327578609170960, 22133686121877016, 1371942095274899] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10932.1
    · exact block10948.1
    · exact block10949.1
    · exact block10950.1
    · exact block10951.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([19985858376447963650, 1196955353584233838, 191007566537728655, 21517324062309421, 1325425215494253] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10932.2.1
    · exact block10948.2.1
    · exact block10949.2.1
    · exact block10950.2.1
    · exact block10951.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([20015784659413550432, 1178212960796472731, 186795819869307293, 20918981126911488, 1280485530634573] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10932.2.2
    · exact block10948.2.2
    · exact block10949.2.2
    · exact block10950.2.2
    · exact block10951.2.2


theorem block10930 : Check 16 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    69410955059662930959 68425455486571380778 67466828937793746344 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([35105056955307228447, 3129108576169347719, 355323805560205495, 23046167977518842, 486299142211621] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10931.1
    · exact block10952.1
    · exact block10953.1
    · exact block10954.1
    · exact block10955.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([34855443975469131594, 3064550188235236396, 346984732402810672, 22448556450907907, 476413820240554] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10931.2.1
    · exact block10952.2.1
    · exact block10953.2.1
    · exact block10954.2.1
    · exact block10955.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([34614483187200028096, 3001564503057819938, 338859416215632979, 21866752058023995, 466729443699963] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10931.2.2
    · exact block10952.2.2
    · exact block10953.2.2
    · exact block10954.2.2
    · exact block10955.2.2


theorem block10830 : Check 17 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    3182777288220954230669 3169983410652861360829 3158034867155163862300 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([2219090368246900820999, 69410955059662930959, 5885286363927362236, 415207306295130275, 11803721969024570, 157267474913220] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10831.1
    · exact block10930.1
    · exact block10956.1
    · exact block10957.1
    · exact block10958.1
    · exact block10959.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([2221885709690971417297, 68425455486571380778, 5760027913226079743, 406379799124301781, 11581924457566580, 159115018233661] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10831.2.1
    · exact block10930.2.1
    · exact block10956.2.1
    · exact block10957.2.1
    · exact block10958.2.1
    · exact block10959.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([2225122077989199238092, 67466828937793746344, 5637751751559999228, 397751622941468033, 11364354922439001, 160984266082154] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10831.2.2
    · exact block10930.2.2
    · exact block10956.2.2
    · exact block10957.2.2
    · exact block10958.2.2
    · exact block10959.2.2


theorem block10965 : Check 12 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    7694402712499825387 7734789343161858352 7775458843504206933 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4810536913572505003, 324956595114976580, 11109418655503460, 447871588543055, 203443715127934] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10966.1
    · exact block10967.1
    · exact block10968.1
    · exact block10969.1
    · exact block10970.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4834964176839770352, 326829892219476279, 11156564756896179, 444260251235210, 200759147577672] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10966.2.1
    · exact block10967.2.1
    · exact block10968.2.1
    · exact block10969.2.1
    · exact block10970.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4859575882234408365, 328714534997575939, 11203963693425728, 440681017927073, 198110004581703] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10966.2.2
    · exact block10967.2.2
    · exact block10968.2.2
    · exact block10969.2.2
    · exact block10970.2.2


theorem block10964 : Check 13 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    10648871937352367243 10691928066023011576 10735442717260697621 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([7694402712499825387, 304564817129356584, 15310699910548650, 4324378422577132, 757111277628335] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10965.1
    · exact block10971.1
    · exact block10972.1
    · exact block10973.1
    · exact block10974.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([7734789343161858352, 305671021143956618, 15159848350250117, 4253965162789295, 737956755890002] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10965.2.1
    · exact block10971.2.1
    · exact block10972.2.1
    · exact block10973.2.1
    · exact block10974.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([7775458843504206933, 306786479729483173, 15011202991801127, 4184830461871628, 719286833594135] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10965.2.2
    · exact block10971.2.2
    · exact block10972.2.2
    · exact block10973.2.2
    · exact block10974.2.2


theorem block10963 : Check 14 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    16487048628810362883 16460591561187903520 16436097371006166669 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10648871937352367243, 445463370362836351, 76413878294518706, 13120823024395658, 1291894544137177] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10964.1
    · exact block10975.1
    · exact block10976.1
    · exact block10977.1
    · exact block10978.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10691928066023011576, 442147032778040045, 75064004847121850, 12811288839344751, 1249367109413447] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10964.2.1
    · exact block10975.2.1
    · exact block10976.2.1
    · exact block10977.2.1
    · exact block10978.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([10735442717260697621, 438901410815069023, 73741821944466672, 12509618957043270, 1208239620770756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10964.2.2
    · exact block10975.2.2
    · exact block10976.2.2
    · exact block10977.2.2
    · exact block10978.2.2


theorem block10962 : Check 15 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    32857703906602219595 32523035360709853904 32197421533107002045 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([16487048628810362883, 1330323345072816899, 209668568371539260, 21185923375075028, 1129583018123649] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10963.1
    · exact block10979.1
    · exact block10980.1
    · exact block10981.1
    · exact block10982.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([16460591561187903520, 1307687261013903593, 205150648129999683, 20619179811795167, 1094775144580244] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10963.2.1
    · exact block10979.2.1
    · exact block10980.2.1
    · exact block10981.2.1
    · exact block10982.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([16436097371006166669, 1285543726487751237, 200742283785832437, 20068215670008875, 1061039868660187] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10963.2.2
    · exact block10979.2.2
    · exact block10980.2.2
    · exact block10981.2.2
    · exact block10982.2.2


theorem block10961 : Check 16 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    68368748496121904355 67301779186602617168 66260976466656559309 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([32857703906602219595, 3325460900676576312, 345488492681387313, 19127187684775078, 222722115061016] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10962.1
    · exact block10983.1
    · exact block10984.1
    · exact block10985.1
    · exact block10986.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([32523035360709853904, 3258662673225522383, 337842306476145331, 18678522394189947, 219648002938622] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10962.2.1
    · exact block10983.2.1
    · exact block10984.2.1
    · exact block10985.2.1
    · exact block10986.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([32197421533107002045, 3193411124007820942, 330379271699484568, 18240548736298725, 216616321112556] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10962.2.2
    · exact block10983.2.2
    · exact block10984.2.2
    · exact block10985.2.2
    · exact block10986.2.2


theorem block10960 : Check 17 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    124069609042252571139 121895686765623202272 119772184716814012373 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([68368748496121904355, 5844932898182111350, 361613540463275444, 7908303864639341, 600416617919151] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10961.1
    · exact block10987.1
    · exact block10988.1
    · exact block10989.1
    · exact block10990.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([67301779186602617168, 5727975482841895157, 354619667627730229, 7793852562560642, 614275701122363] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10961.2.1
    · exact block10987.2.1
    · exact block10988.2.1
    · exact block10989.2.1
    · exact block10990.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([66260976466656559309, 5613612853009841614, 347768671452748691, 7681313632476925, 628454685843123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10961.2.2
    · exact block10987.2.2
    · exact block10988.2.2
    · exact block10989.2.2
    · exact block10990.2.2


theorem block10829 : Check 18 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    4748033668981289525515 4707995017495668308261 4669430224200640395582 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([3182777288220954230669, 124069609042252571139, 7520048108635133476, 273464195177718195, 20479191858722013, 7590469671532118] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10830.1
    · exact block10960.1
    · exact block10991.1
    · exact block10992.1
    · exact block10993.1
    · exact block10994.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([3169983410652861360829, 121895686765623202272, 7384582430426943909, 271062631568032252, 21537651902593138, 8231852870223036] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10830.2.1
    · exact block10960.2.1
    · exact block10991.2.1
    · exact block10992.2.1
    · exact block10993.2.1
    · exact block10994.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([3158034867155163862300, 119772184716814012373, 7251852655621407574, 268764787359485739, 22656785505140413, 8927431978437951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10830.2.2
    · exact block10960.2.2
    · exact block10991.2.2
    · exact block10992.2.2
    · exact block10993.2.2
    · exact block10994.2.2


theorem block11001 : Check 12 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    5971730715032972078 5997943506237399992 6024325080166289752 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([3881632214140687750, 236448389287743427, 7259874046851280, 638902267739349, 239346056140439] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11002.1
    · exact block11003.1
    · exact block11004.1
    · exact block11005.1
    · exact block11006.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([3898330521664645960, 237610831546392651, 7278722980390091, 633194499700161, 235922292615343] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11002.2.1
    · exact block11003.2.1
    · exact block11004.2.1
    · exact block11005.2.1
    · exact block11006.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([3915143519509080672, 238779326741807271, 7297701069908918, 627542530225658, 232547504857239] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11002.2.2
    · exact block11003.2.2
    · exact block11004.2.2
    · exact block11005.2.2
    · exact block11006.2.2


theorem block11000 : Check 13 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    8325790291530265022 8347457241264524544 8369473371860959192 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([5971730715032972078, 220130165542738906, 17684541553714644, 4885811620289614, 765205188560162] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11001.1
    · exact block11007.1
    · exact block11008.1
    · exact block11009.1
    · exact block11010.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([5997943506237399992, 220529422228118398, 17482860464199969, 4804931305391152, 745744018053828] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11001.2.1
    · exact block11007.2.1
    · exact block11008.2.1
    · exact block11009.2.1
    · exact block11010.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6024325080166289752, 220935631958899757, 17284069133701875, 4725535377435153, 726777796043843] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11001.2.2
    · exact block11007.2.2
    · exact block11008.2.2
    · exact block11009.2.2
    · exact block11010.2.2


theorem block10999 : Check 14 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    14245308809588145726 14186466966453390216 14129582357680326392 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([8325790291530265022, 432165568638542144, 84327916980277436, 13110379418869502, 1174488751191314] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11000.1
    · exact block11011.1
    · exact block11012.1
    · exact block11013.1
    · exact block11014.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([8347457241264524544, 427775673941661941, 82865156367363914, 12807470100394752, 1137596101637759] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11000.2.1
    · exact block11011.2.1
    · exact block11012.2.1
    · exact block11013.2.1
    · exact block11014.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([8369473371860959192, 423466450844926008, 81431761716544098, 12512040652362193, 1101862311706913] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11000.2.2
    · exact block11011.2.2
    · exact block11012.2.2
    · exact block11013.2.2
    · exact block11014.2.2


theorem block10998 : Check 15 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    31095613911925954238 30727167958517428784 30367407723449727312 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([14245308809588145726, 1399686381450989392, 209543645985435412, 19064472849428334, 856463493608550] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10999.1
    · exact block11015.1
    · exact block11016.1
    · exact block11017.1
    · exact block11018.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([14186466966453390216, 1375869973467655710, 205233525984084293, 18587550008324398, 833436277399320] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10999.2.1
    · exact block11015.2.1
    · exact block11016.2.1
    · exact block11017.2.1
    · exact block11018.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([14129582357680326392, 1352547035989525314, 201022422300440263, 18122952867566226, 811028180032054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10999.2.2
    · exact block11015.2.2
    · exact block11016.2.2
    · exact block11017.2.2
    · exact block11018.2.2


theorem block10997 : Check 16 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    65645676383351179006 64609735872178823840 63596947440756809992 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([31095613911925954238, 3318818773267313797, 313840168841688489, 14580476861103799, 48310845679318] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10998.1
    · exact block11019.1
    · exact block11020.1
    · exact block11021.1
    · exact block11022.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([30727167958517428784, 3255765333732697561, 307445192711363709, 14281019765521368, 47999139400111] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10998.2.1
    · exact block11019.2.1
    · exact block11020.2.1
    · exact block11021.2.1
    · exact block11022.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([30367407723449727312, 3194075518653230368, 301190115225677227, 13987805361140741, 47689444280161] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10998.2.2
    · exact block11019.2.2
    · exact block11020.2.2
    · exact block11021.2.2
    · exact block11022.2.2


theorem block10996 : Check 17 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    116313241297939439630 114358894475016162120 112446126545676576424 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([65645676383351179006, 5432066681309368716, 292073344643195598, 5597504271522759, 1384440999243016] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10997.1
    · exact block11023.1
    · exact block11024.1
    · exact block11025.1
    · exact block11026.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([64609735872178823840, 5332182934701995295, 287093595073021574, 5578649320843755, 1433254075116124] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10997.2.1
    · exact block11023.2.1
    · exact block11024.2.1
    · exact block11025.2.1
    · exact block11026.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([63596947440756809992, 5234324493413176199, 282203734671078133, 5561028562907452, 1483788218465199] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10997.2.2
    · exact block11023.2.2
    · exact block11024.2.2
    · exact block11025.2.2
    · exact block11026.2.2


theorem block10995 : Check 18 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    175653223065216954510 172996618272236935664 170409197369743395488 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([116313241297939439630, 6541141754494562187, 237257275920165379, 35542775678687403, 11206517969940712] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10996.1
    · exact block11027.1
    · exact block11028.1
    · exact block11029.1
    · exact block11030.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([114358894475016162120, 6438613967583046704, 238356365486526059, 37824512111692062, 12367181081601782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10996.2.1
    · exact block11027.2.1
    · exact block11028.2.1
    · exact block11029.2.1
    · exact block11030.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([112446126545676576424, 6338088086293120936, 239643083897494983, 40267601510320141, 13648054490732967] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10996.2.2
    · exact block11027.2.2
    · exact block11028.2.2
    · exact block11029.2.2
    · exact block11030.2.2


theorem block10828 : Check 19 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    6899386958499829050207 6841662420915387480805 6787403538964007872302 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([4748033668981289525515, 175653223065216954510, 7862103646721130059, 785628694484400674, 202749925415736071, 39581981422307426] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10829.1
    · exact block10995.1
    · exact block11031.1
    · exact block11032.1
    · exact block11033.1
    · exact block11034.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([4707995017495668308261, 172996618272236935664, 7902843197545618538, 847893394225178800, 227899488197181565, 47626943804257662] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10829.2.1
    · exact block10995.2.1
    · exact block11031.2.1
    · exact block11032.2.1
    · exact block11033.2.1
    · exact block11034.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([4669430224200640395582, 170409197369743395488, 7954646836585987476, 916661859575080252, 256608673665217429, 57307029477194010] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10829.2.2
    · exact block10995.2.2
    · exact block11031.2.2
    · exact block11032.2.2
    · exact block11033.2.2
    · exact block11034.2.2


theorem block11042 : Check 12 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    4832926376559011155 4850806137726491485 4868796641983348704 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([3237203953971939219, 179759001736796966, 5338310190752324, 794550960816725, 256583335531577] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11043.1
    · exact block11044.1
    · exact block11045.1
    · exact block11046.1
    · exact block11047.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([3249103341903619269, 180528464503181612, 5343262460990111, 787257349428483, 252784096996575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11043.2.1
    · exact block11044.2.1
    · exact block11045.2.1
    · exact block11046.2.1
    · exact block11047.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([3261079398113110680, 181301479459990187, 5348313852550686, 780038059573830, 249041113921094] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11043.2.2
    · exact block11044.2.2
    · exact block11045.2.2
    · exact block11046.2.2
    · exact block11047.2.2


theorem block11041 : Check 13 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    6863042257881865243 6872649625930312293 6882552348914836608 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4832926376559011155, 173220105020363411, 19570455997393532, 5090116785613179, 736272505180019] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11042.1
    · exact block11048.1
    · exact block11049.1
    · exact block11050.1
    · exact block11051.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4850806137726491485, 173246259590546030, 19340899964793937, 5006419098904558, 717900072465764] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11042.2.1
    · exact block11048.2.1
    · exact block11049.2.1
    · exact block11050.2.1
    · exact block11051.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4868796641983348704, 173278782465619482, 19114584333606388, 4924238928660916, 699986092676839] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11042.2.2
    · exact block11048.2.2
    · exact block11049.2.2
    · exact block11050.2.2
    · exact block11051.2.2


theorem block11040 : Check 14 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    12773271417183162035 12700186800453189413 12628951267045786144 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6863042257881865243, 427765826120544092, 86418299183959157, 12427502769593989, 1023955080932290] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11041.1
    · exact block11052.1
    · exact block11053.1
    · exact block11054.1
    · exact block11055.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6872649625930312293, 422934936880405680, 84970602354129520, 12151905186071833, 993891064139034] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11041.2.1
    · exact block11052.2.1
    · exact block11053.2.1
    · exact block11054.2.1
    · exact block11055.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([6882552348914836608, 418186611333487637, 83550878074467997, 11882799928717957, 964709747302618] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11041.2.2
    · exact block11052.2.2
    · exact block11053.2.2
    · exact block11054.2.2
    · exact block11055.2.2


theorem block11039 : Check 15 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    29234986313092420939 28874556785001365373 28521813951406330288 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([12773271417183162035, 1398297895709744259, 197631659670302656, 16330441176459727, 599861281083114] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11040.1
    · exact block11056.1
    · exact block11057.1
    · exact block11058.1
    · exact block11059.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([12700186800453189413, 1375356888613185567, 193813620086788050, 15956457929577912, 586333738330315] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11040.2.1
    · exact block11056.2.1
    · exact block11057.2.1
    · exact block11058.2.1
    · exact block11059.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([12628951267045786144, 1352864449873013688, 190077362211471948, 15591269131011955, 573111256795333] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11040.2.2
    · exact block11056.2.2
    · exact block11057.2.2
    · exact block11058.2.2
    · exact block11059.2.2


theorem block11038 : Check 16 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    61077533469256013283 60150020097665852685 59241452344312285056 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([29234986313092420939, 3129943519390819073, 269706270331626700, 10313306460424399, 1419146526137] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11039.1
    · exact block11060.1
    · exact block11061.1
    · exact block11062.1
    · exact block11063.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([28874556785001365373, 3074685614820120846, 264738618222629186, 10132150787816267, 1420721893721] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11039.2.1
    · exact block11060.2.1
    · exact block11061.2.1
    · exact block11062.2.1
    · exact block11063.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([28521813951406330288, 3020529296304819711, 259868586305533753, 9954224823450798, 1422299010092] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11039.2.2
    · exact block11060.2.2
    · exact block11061.2.2
    · exact block11062.2.2
    · exact block11063.2.2


theorem block11037 : Check 17 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    104851860063340050011 103217056070121270661 101614262498192384920 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([61077533469256013283, 4774251808060551700, 223284577565533585, 5684315670890489, 2474010409895090] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11038.1
    · exact block11064.1
    · exact block11065.1
    · exact block11066.1
    · exact block11067.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([60150020097665852685, 4694839872390298793, 220078269018058598, 5780554135567444, 2591300285091442] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11038.2.1
    · exact block11064.2.1
    · exact block11065.2.1
    · exact block11066.2.1
    · exact block11067.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([59241452344312285056, 4616880541744839678, 216923801743793313, 5880255198188395, 2714150733019643] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11038.2.2
    · exact block11064.2.2
    · exact block11065.2.2
    · exact block11066.2.2
    · exact block11067.2.2


theorem block11036 : Check 18 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    156258275458180235027 154387718582378145805 152587032861763769360 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([104851860063340050011, 5453498669551911029, 238378110127964652, 56601302740143453, 15381856729322165] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11037.1
    · exact block11068.1
    · exact block11069.1
    · exact block11070.1
    · exact block11071.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([103217056070121270661, 5385732662519012491, 244253330658936972, 60827978171393817, 17264123425355359] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11037.2.1
    · exact block11068.2.1
    · exact block11069.2.1
    · exact block11070.2.1
    · exact block11071.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([101614262498192384920, 5319538357138451317, 250556912190205016, 65408439565727770, 19376721737222805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11037.2.2
    · exact block11068.2.2
    · exact block11069.2.2
    · exact block11070.2.2
    · exact block11071.2.2


theorem block11035 : Check 19 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    254493836412644194107 258006518749374958445 262301948581997459800 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([156258275458180235027, 7675841459784723341, 1129756287699846532, 278437260069894627, 50292878072076720] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11036.1
    · exact block11072.1
    · exact block11073.1
    · exact block11074.1
    · exact block11075.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([154387718582378145805, 7852348082882137011, 1235431572903043613, 317451272420442596, 61951064800781673] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11036.2.1
    · exact block11072.2.1
    · exact block11073.2.1
    · exact block11074.2.1
    · exact block11075.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([152587032861763769360, 8050193317412142995, 1353530880204051886, 362738782652881338, 76311688196693650] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11036.2.2
    · exact block11072.2.2
    · exact block11073.2.2
    · exact block11074.2.2
    · exact block11075.2.2


theorem block10827 : Check 20 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    10811727028006476292637 10954090610928455764087 11137416551662196882566 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([6899386958499829050207, 254493836412644194107, 23156535318747590442, 4627714019003727174, 838461210664898648, 120196070525363060] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10828.1
    · exact block11035.1
    · exact block11076.1
    · exact block11077.1
    · exact block11078.1
    · exact block11079.1
  · refine merge cos48 48 (charge 2240 4 2) 19 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([6841662420915387480805, 258006518749374958445, 25415683159681940912, 5347928803001978798, 1032457839870297925, 165773271945591391] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10828.2.1
    · exact block11035.2.1
    · exact block11076.2.1
    · exact block11077.2.1
    · exact block11078.2.1
    · exact block11079.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([6787403538964007872302, 262301948581997459800, 28017777121470837455, 6208934157728222299, 1278143202459868184, 228632912635427357] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10828.2.2
    · exact block11035.2.2
    · exact block11076.2.2
    · exact block11077.2.2
    · exact block11078.2.2
    · exact block11079.2.2


theorem block11088 : Check 12 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    4144227398930707963 4157578400351347116 4171011454441027217 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([2831234222139872043, 146780921029305044, 4436505112177932, 879009899068710, 258835568370405] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11089.1
    · exact block11090.1
    · exact block11091.1
    · exact block11092.1
    · exact block11093.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([2840420800995011236, 147346235823592819, 4434919039727318, 870933583015436, 254986322352734] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11089.2.1
    · exact block11090.2.1
    · exact block11091.2.1
    · exact block11092.2.1
    · exact block11093.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([2849664345356836345, 147913956567332123, 4433427526268158, 862940212349993, 251194319993645] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11089.2.2
    · exact block11090.2.2
    · exact block11091.2.2
    · exact block11092.2.2
    · exact block11093.2.2


theorem block11087 : Check 13 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    5989766192260688371 5993425154385588348 5997344836653824753 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4144227398930707963, 148241557622802642, 20329263081516897, 5021935192472953, 687630764501203] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11088.1
    · exact block11094.1
    · exact block11095.1
    · exact block11096.1
    · exact block11097.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4157578400351347116, 148093324926159037, 20093535954878183, 4941207093205608, 671041545332068] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11088.2.1
    · exact block11094.2.1
    · exact block11095.2.1
    · exact block11096.2.1
    · exact block11097.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([4171011454441027217, 147951178950418855, 19861057348734245, 4861904172925177, 654852544138697] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11088.2.2
    · exact block11094.2.2
    · exact block11095.2.2
    · exact block11096.2.2
    · exact block11097.2.2


theorem block11086 : Check 14 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    11726549116354558235 11651377567032290388 11577866292304693737 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([5989766192260688371, 417623899495889878, 84034874028944491, 11405652652693892, 873366659117407] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11087.1
    · exact block11098.1
    · exact block11099.1
    · exact block11100.1
    · exact block11101.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([5993425154385588348, 412820263127085872, 82687248661494727, 11165681835669605, 849657563294641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11087.2.1
    · exact block11098.2.1
    · exact block11099.2.1
    · exact block11100.2.1
    · exact block11101.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([5997344836653824753, 408094413722536276, 81364462042513447, 10931049479986051, 826592093168901] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11087.2.2
    · exact block11098.2.2
    · exact block11099.2.2
    · exact block11100.2.2
    · exact block11101.2.2


theorem block11085 : Check 15 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    27186620569665164323 26857867990238023204 26535572667249686577 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([11726549116354558235, 1338413243871832437, 179624415789129312, 13608056946415164, 395106319472366] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11086.1
    · exact block11102.1
    · exact block11103.1
    · exact block11104.1
    · exact block11105.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([11651377567032290388, 1317557501912670415, 176391622381411135, 13325803697217634, 387859527471123] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11086.2.1
    · exact block11102.2.1
    · exact block11103.2.1
    · exact block11104.2.1
    · exact block11105.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([11577866292304693737, 1297084857560546674, 173222936097283959, 13049534928142349, 380745651578079] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11086.2.2
    · exact block11102.2.2
    · exact block11103.2.2
    · exact block11104.2.2
    · exact block11105.2.2


theorem block11084 : Check 16 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    55516942690998524283 54725610498723424172 53949123239040993345 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([27186620569665164323, 2840060485539214885, 224361629032699186, 6998294121708308, 75858021262160] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11085.1
    · exact block11106.1
    · exact block11107.1
    · exact block11108.1
    · exact block11109.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([26857867990238023204, 2793774884017101785, 220654151097609416, 6894381140763569, 76475843845406] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11085.2.1
    · exact block11106.2.1
    · exact block11107.2.1
    · exact block11108.2.1
    · exact block11109.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([26535572667249686577, 2748336215598487989, 217011762409425219, 6792030312657590, 77098698259670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11085.2.2
    · exact block11106.2.2
    · exact block11107.2.2
    · exact block11108.2.2
    · exact block11109.2.2


theorem block11083 : Check 17 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    92345100565681707707 91036053207158117460 89751156461209242385 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([55516942690998524283, 4057504442008750524, 168751165173483972, 8077107289700678, 3726683823696388] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11084.1
    · exact block11110.1
    · exact block11111.1
    · exact block11112.1
    · exact block11113.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([54725610498723424172, 3996834271572258034, 166906502547057067, 8340555076946981, 3944669516559751] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11084.2.1
    · exact block11110.2.1
    · exact block11111.2.1
    · exact block11112.2.1
    · exact block11113.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([53949123239040993345, 3937164508181628764, 165094044694835932, 8614174680251449, 4175405891944387] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11084.2.2
    · exact block11110.2.2
    · exact block11111.2.2
    · exact block11112.2.2
    · exact block11113.2.2


theorem block11082 : Check 18 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    138130902963655461051 137088848632420141844 136131510798526458057 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([92345100565681707707, 4521939778017312185, 279264537180805693, 81041798395568856, 19662358302357240] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11083.1
    · exact block11114.1
    · exact block11115.1
    · exact block11116.1
    · exact block11117.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([91036053207158117460, 4486437616569881064, 291337094156789268, 87836009386098210, 22403245786555670] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11083.2.1
    · exact block11114.2.1
    · exact block11115.2.1
    · exact block11116.2.1
    · exact block11117.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([89751156461209242385, 4452556456346480250, 304275624127445513, 95277137520722580, 25526206676472425] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11083.2.2
    · exact block11114.2.2
    · exact block11115.2.2
    · exact block11116.2.2
    · exact block11117.2.2


theorem block11081 : Check 19 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    252153984959585631371 259706030342659337900 268519128670451647033 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([138130902963655461051, 8080499945557633941, 1540670208434845539, 357154281709029493, 60878775896491380] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11082.1
    · exact block11118.1
    · exact block11119.1
    · exact block11120.1
    · exact block11121.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([137088848632420141844, 8422582372052249465, 1700587865264835458, 412416673415618729, 76567526135334376] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11082.2.1
    · exact block11118.2.1
    · exact block11119.2.1
    · exact block11120.2.1
    · exact block11121.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([136131510798526458057, 8802067803281877857, 1881230024322069327, 477523918452990481, 96299341965300430] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11082.2.2
    · exact block11118.2.2
    · exact block11119.2.2
    · exact block11120.2.2
    · exact block11121.2.2


theorem block11080 : Check 20 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    664427359887958050931 731972874860346349668 813117047095750240409 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([252153984959585631371, 29300210104521698793, 5950107633038632932, 1024809129483796047, 142201172236885334] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11081.1
    · exact block11122.1
    · exact block11123.1
    · exact block11124.1
    · exact block11125.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([259706030342659337900, 32628971890606793711, 6953859426943020868, 1284863571345058255, 201675553947393568] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11081.2.1
    · exact block11122.2.1
    · exact block11123.2.1
    · exact block11124.2.1
    · exact block11125.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([268519128670451647033, 36502289735694646735, 8172063971770616637, 1621052253329260439, 286024569419392885] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11081.2.2
    · exact block11122.2.2
    · exact block11123.2.2
    · exact block11124.2.2
    · exact block11125.2.2


theorem block11126 : Check 20 3 (many cos48 48 21 2 (many cos48 48 22 1 (many cos48 48 24 1 start)))
    99508767521050183140 117390097038856098426 139679253463926848972 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 2 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([37806808232195689364, 7572346259830087348, 1243832517112967414, 167736440564795090] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11127.1
    · exact block11128.1
    · exact block11129.1
    · exact block11130.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 2 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([42616193996185409350, 8955858701228254084, 1589848583893801845, 245070978571942804] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11127.2.1
    · exact block11128.2.1
    · exact block11129.2.1
    · exact block11130.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 2 (many cos48 48 22 1 (many cos48 48 24 1 start)))
      (fun i => ([48276941133020826324, 10662108973150138442, 2047097911052645261, 358060444921681108] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11127.2.2
    · exact block11128.2.2
    · exact block11129.2.2
    · exact block11130.2.2


theorem block10826 : Check 21 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
    22932826185712204298651 24869697393401173160175 27299832289530227636288 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([10811727028006476292637, 664427359887958050931, 99508767521050183140, 16333345048808499906, 2263833275852113654, 271893500352846447] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10827.1
    · exact block11080.1
    · exact block11126.1
    · exact block11131.1
    · exact block11132.1
    · exact block11133.1
  · refine merge cos48 48 (charge 2240 4 2) 20 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([10954090610928455764087, 731972874860346349668, 117390097038856098426, 20452497741189674888, 3124997873262197358, 439828223714380709] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10827.2.1
    · exact block11080.2.1
    · exact block11126.2.1
    · exact block11131.2.1
    · exact block11132.2.1
    · exact block11133.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 5 (many cos48 48 22 1 (many cos48 48 24 1 start))
      (fun i => ([11137416551662196882566, 813117047095750240409, 139679253463926848972, 25901780975424760057, 4364563070818507317, 711487645437281276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block10827.2.2
    · exact block11080.2.2
    · exact block11126.2.2
    · exact block11131.2.2
    · exact block11132.2.2
    · exact block11133.2.2


theorem block11143 : Check 12 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    3763388970742738062 3774480464788378352 3785640042546878671 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([2598932471753819358, 129399909660312251, 4011883722225447, 903834300570400, 253082172172323] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11144.1
    · exact block11145.1
    · exact block11146.1
    · exact block11147.1
    · exact block11148.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([2606723555104636408, 129865646403327812, 4007586848771747, 895621569761705, 249360240888935] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11144.2.1
    · exact block11145.2.1
    · exact block11146.2.1
    · exact block11147.2.1
    · exact block11148.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([2614561826708471887, 130333273249244397, 4003382597515549, 887492461567898, 245693045869106] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11144.2.2
    · exact block11145.2.2
    · exact block11146.2.2
    · exact block11147.2.2
    · exact block11148.2.2


theorem block11142 : Check 13 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    5493502535528141382 5494743520572731384 5496219104087089527 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([3763388970742738062, 135084390105911105, 20199227818374538, 4826592990703801, 637875037162746] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11143.1
    · exact block11149.1
    · exact block11150.1
    · exact block11151.1
    · exact block11152.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([3774480464788378352, 134871180113683576, 19970303289728457, 4751174634617434, 623046725852723] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11143.2.1
    · exact block11149.2.1
    · exact block11150.2.1
    · exact block11151.2.1
    · exact block11152.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([3785640042546878671, 134663721952094354, 19744448546920267, 4677047215066794, 608563119702013] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11143.2.2
    · exact block11149.2.2
    · exact block11150.2.2
    · exact block11151.2.2
    · exact block11152.2.2


theorem block11141 : Check 14 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    10967447472686665902 10895933414368239744 10825883124142612975 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([5493502535528141382, 401962872728977886, 79727871031286701, 10399198515939204, 749918629110380] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11142.1
    · exact block11153.1
    · exact block11154.1
    · exact block11155.1
    · exact block11156.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([5494743520572731384, 397411030388662676, 78503097115535709, 10191586116088722, 731035262406927] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11142.2.1
    · exact block11153.2.1
    · exact block11154.2.1
    · exact block11155.2.1
    · exact block11156.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([5496219104087089527, 392929731209140417, 77299882857637436, 9988341986550591, 712627389342671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11142.2.2
    · exact block11153.2.2
    · exact block11154.2.2
    · exact block11155.2.2
    · exact block11156.2.2


theorem block11140 : Check 15 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    25267577082774614278 24974993714021029264 24687794312282124247 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([10967447472686665902, 1255901881742036772, 161835077408721059, 11398811880886768, 256919884623263] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11141.1
    · exact block11157.1
    · exact block11158.1
    · exact block11159.1
    · exact block11160.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([10895933414368239744, 1237309893751216113, 159110845898720449, 11183469908669511, 253113187271593] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11141.2.1
    · exact block11157.2.1
    · exact block11158.2.1
    · exact block11159.2.1
    · exact block11160.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([10825883124142612975, 1219040356498729166, 156436905721300101, 10972274767451657, 249362892501406] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11141.2.2
    · exact block11157.2.2
    · exact block11158.2.2
    · exact block11159.2.2
    · exact block11160.2.2


theorem block11139 : Check 16 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    50321593725400148526 49650957063018740808 48992028034306991551 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([25267577082774614278, 2550384311962821724, 187141170937109287, 4876516987358155, 219093802304788] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11140.1
    · exact block11161.1
    · exact block11162.1
    · exact block11163.1
    · exact block11164.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([24974993714021029264, 2511760545454125260, 184342271486418425, 4815947198753317, 222134958160070] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11140.2.1
    · exact block11161.2.1
    · exact block11162.2.1
    · exact block11163.2.1
    · exact block11164.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([24687794312282124247, 2473790951126883142, 181587736032039899, 4756154843967919, 225218327116949] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11140.2.2
    · exact block11161.2.2
    · exact block11162.2.2
    · exact block11163.2.2
    · exact block11164.2.2


theorem block11138 : Check 17 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    81597212293630643102 80552476626651039192 79526814584787336783 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([50321593725400148526, 3450717796193625145, 134042820205537887, 11696492685138040, 4910046739010428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11139.1
    · exact block11165.1
    · exact block11166.1
    · exact block11167.1
    · exact block11168.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([49650957063018740808, 3404030397106857286, 133166232256599114, 12169663244952585, 5241099298786165] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11139.2.1
    · exact block11165.2.1
    · exact block11166.2.1
    · exact block11167.2.1
    · exact block11168.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([48992028034306991551, 3358050088258783429, 132317875714654893, 12663914560619641, 5594472582408241] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11139.2.2
    · exact block11165.2.2
    · exact block11166.2.2
    · exact block11167.2.2
    · exact block11168.2.2


theorem block11137 : Check 18 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    124672996056082127998 124375110199880495416 124188096348514875951 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([81597212293630643102, 3891197930087755095, 343043131114788819, 104323247807140827, 23426327822875376] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11138.1
    · exact block11169.1
    · exact block11170.1
    · exact block11171.1
    · exact block11172.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([80552476626651039192, 3882695069682915690, 361920401118866162, 113837177243170979, 27012107320741968] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11138.2.1
    · exact block11169.2.1
    · exact block11170.2.1
    · exact block11171.2.1
    · exact block11172.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([79526814584787336783, 3876286452898526213, 382235110123586291, 124343735029322764, 31146748539683127] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11138.2.2
    · exact block11169.2.2
    · exact block11170.2.2
    · exact block11171.2.2
    · exact block11172.2.2


theorem block11136 : Check 19 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    257225928207694293342 268789769203083331536 282161196616702588503 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([124672996056082127998, 8898910376436531207, 1940616456945736561, 427107857318726229, 69962671201437431] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11137.1
    · exact block11173.1
    · exact block11174.1
    · exact block11175.1
    · exact block11176.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([124375110199880495416, 9411597018050143636, 2156146848627475249, 498223592777782998, 89450220178326570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11137.2.1
    · exact block11173.2.1
    · exact block11174.2.1
    · exact block11175.2.1
    · exact block11176.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([124188096348514875951, 9980896703718358511, 2401674775504689466, 582996189890299432, 114365871864919716] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11137.2.2
    · exact block11173.2.2
    · exact block11174.2.2
    · exact block11175.2.2
    · exact block11176.2.2


theorem block11135 : Check 20 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    752962936667791196222 841903295582130454056 949521637927550088911 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([257225928207694293342, 35465587755061450842, 7145051554371960688, 1186123362479655818, 160945094708078341] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11136.1
    · exact block11177.1
    · exact block11178.1
    · exact block11179.1
    · exact block11180.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([268789769203083331536, 39866048842649074180, 8424107446408647425, 1508528543465839420, 233352720821258090] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11136.2.1
    · exact block11177.2.1
    · exact block11178.2.1
    · exact block11179.2.1
    · exact block11180.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([282161196616702588503, 45029764981772089925, 9994986723562086136, 1932164587500838294, 338335830697118021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11136.2.2
    · exact block11177.2.2
    · exact block11178.2.2
    · exact block11179.2.2
    · exact block11180.2.2


theorem block11181 : Check 20 3 (many cos48 48 21 1 (many cos48 48 22 2 (many cos48 48 24 1 start)))
    118939218288980855421 141591841872439576025 170176343212933082975 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 1 (many cos48 48 22 2 (many cos48 48 24 1 start)))
      (fun i => ([46084843599717737345, 9024248390865598538, 1432752081205152240, 189482421200962496] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11182.1
    · exact block11183.1
    · exact block11184.1
    · exact block11185.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 1 (many cos48 48 22 2 (many cos48 48 24 1 start)))
      (fun i => ([52366880954115019835, 10773755197374721135, 1859581376346847633, 283431652239257223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11182.2.1
    · exact block11183.2.1
    · exact block11184.2.1
    · exact block11185.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 1 (many cos48 48 22 2 (many cos48 48 24 1 start)))
      (fun i => ([59829271944454514205, 12958849664521202301, 2433522560611208339, 423962819252106862] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11182.2.2
    · exact block11183.2.2
    · exact block11184.2.2
    · exact block11185.2.2


theorem block11134 : Check 21 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
    2249504560214226769518 2679082917243081169584 3235054656888273611431 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([752962936667791196222, 118939218288980855421, 19065784511997332235, 2579734718201839561, 306096122762118146] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11135.1
    · exact block11181.1
    · exact block11186.1
    · exact block11187.1
    · exact block11188.1
  · refine merge cos48 48 (charge 2240 4 2) 20 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([841903295582130454056, 141591841872439576025, 24171303151500524502, 3630625350939262864, 509599988460319227] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11135.2.1
    · exact block11181.2.1
    · exact block11186.2.1
    · exact block11187.2.1
    · exact block11188.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 4 (many cos48 48 22 2 (many cos48 48 24 1 start))
      (fun i => ([949521637927550088911, 170176343212933082975, 31037020505418335776, 5176855337308435416, 848400645834304174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11135.2.2
    · exact block11181.2.2
    · exact block11186.2.2
    · exact block11187.2.2
    · exact block11188.2.2


theorem block11190 : Check 20 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
    141857479447847167382 170412497440364825492 206912393837787794741 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
      (fun i => ([56234042873506085770, 10695552548917422310, 1644985099317757436, 213787511127932315] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11191.1
    · exact block11192.1
    · exact block11193.1
    · exact block11194.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
      (fun i => ([64376565454804247604, 12896142378763110566, 2169737016027966723, 327779190080789227] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11191.2.1
    · exact block11192.2.1
    · exact block11193.2.1
    · exact block11194.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
      (fun i => ([74143237279397814737, 15681366763412946184, 2888378780045075307, 502551327171424902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11191.2.2
    · exact block11192.2.2
    · exact block11193.2.2
    · exact block11194.2.2


theorem block11189 : Check 21 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
    312838568157070216620 396570542202960114040 511364606657833215551 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
      (fun i => ([141857479447847167382, 22170337719701292347, 2933600828655196425, 344481555894117257] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11190.1
    · exact block11195.1
    · exact block11196.1
    · exact block11197.1
  · refine merge cos48 48 (charge 2240 4 2) 20 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
      (fun i => ([170412497440364825492, 28477096613214454972, 4213854774498222919, 591150973666235461] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11190.2.1
    · exact block11195.2.1
    · exact block11196.2.1
    · exact block11197.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 3 (many cos48 48 22 3 (many cos48 48 24 1 start))
      (fun i => ([206912393837787794741, 37105978329478847505, 6141728261994831379, 1014450462404294904] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11190.2.2
    · exact block11195.2.2
    · exact block11196.2.2
    · exact block11197.2.2


theorem block9429 : Check 22 6 (many cos48 48 24 1 start)
    1480248825232918621906519 1587426669507668093290482 1723895326518246986150471 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 21 6 (many cos48 48 24 1 start)
      (fun i => ([1009372944642653039634987, 22932826185712204298651, 2249504560214226769518, 312838568157070216620, 40558515607018102278, 4646077568959493953, 491112575151913621] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9430.1
    · exact block10826.1
    · exact block11134.1
    · exact block11189.1
    · exact block11198.1
    · exact block11199.1
    · exact block11200.1
  · refine merge cos48 48 (charge 2240 4 2) 21 6 (many cos48 48 24 1 start)
      (fun i => ([1049958608709439219295694, 24869697393401173160175, 2679082917243081169584, 396570542202960114040, 55752820898382638177, 7265879800601404344, 932880516078200855] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9430.2.1
    · exact block10826.2.1
    · exact block11134.2.1
    · exact block11189.2.1
    · exact block11198.2.1
    · exact block11199.2.1
    · exact block11200.2.1
  · refine merge cos48 48 (charge 2240 4 3) 21 6 (many cos48 48 24 1 start)
      (fun i => ([1099241318857408191706547, 27299832289530227636288, 3235054656888273611431, 511364606657833215551, 78310716181253650555, 11595947526982789111, 1772029675699374874] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9430.2.2
    · exact block10826.2.2
    · exact block11134.2.2
    · exact block11189.2.2
    · exact block11198.2.2
    · exact block11199.2.2
    · exact block11200.2.2


theorem block11214 : Check 9 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    333352397014343727253 334547381753678163615 335881833730708207329 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([225231080646839057003, 8942516450505604201, 447618656306429090, 9535501043717858, 307987896628366, 122702967617710] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11215.1
    · exact block11216.1
    · exact block11217.1
    · exact block11218.1
    · exact block11219.1
    · exact block11220.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([227528363233666879129, 8849536934638348495, 443417511682732128, 9477208346163694, 310060336667729, 123975365375018] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11215.2.1
    · exact block11216.2.1
    · exact block11217.2.1
    · exact block11218.2.1
    · exact block11219.2.1
    · exact block11220.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([229953022966394428075, 8757601970174105631, 439256606634571698, 9419332744494166, 312147837352997, 125260957565062] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11215.2.2
    · exact block11216.2.2
    · exact block11217.2.2
    · exact block11218.2.2
    · exact block11219.2.2
    · exact block11220.2.2


theorem block11213 : Check 10 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    446287152088298656995 446526098410855970321 446914062442159384547 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([333352397014343727253, 10165713814013040219, 250385855727293002, 12841157167331669, 2802291912285188, 334586823858091] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11214.1
    · exact block11221.1
    · exact block11222.1
    · exact block11223.1
    · exact block11224.1
    · exact block11225.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([334547381753678163615, 10073728810120044525, 249167262533418468, 12960288233811385, 2837803277243038, 340335429883403] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11214.2.1
    · exact block11221.2.1
    · exact block11222.2.1
    · exact block11223.2.1
    · exact block11224.2.1
    · exact block11225.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([335881833730708207329, 9982633424177642497, 247961370482421131, 13080731554860565, 2873790953300007, 346182803908164] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11214.2.2
    · exact block11221.2.2
    · exact block11222.2.2
    · exact block11223.2.2
    · exact block11224.2.2
    · exact block11225.2.2


theorem block11212 : Check 11 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    559535229205773144345 559412995546398808367 559448538745493942483 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([446287152088298656995, 9460674928292173343, 354544452330491614, 50642185276556801, 4997010252090898, 262940595039795] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11213.1
    · exact block11226.1
    · exact block11227.1
    · exact block11228.1
    · exact block11229.1
    · exact block11230.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([446526098410855970321, 9407280247120612015, 357449245003639907, 51273832941760780, 5070951232467419, 266941570402053] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11213.2.1
    · exact block11226.2.1
    · exact block11227.2.1
    · exact block11228.2.1
    · exact block11229.2.1
    · exact block11230.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([446914062442159384547, 9354527099766147772, 360393434360577315, 51913946527235547, 5146001243113355, 271003425689858] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11213.2.2
    · exact block11226.2.2
    · exact block11227.2.2
    · exact block11228.2.2
    · exact block11229.2.2
    · exact block11230.2.2


theorem block11211 : Check 12 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    718496459186795186543 719146363508658893309 719970441620415093139 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([559535229205773144345, 11777775652968846495, 873211629767576684, 75089784594258429, 3091390482809459, 16070452033714] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11212.1
    · exact block11231.1
    · exact block11232.1
    · exact block11233.1
    · exact block11234.1
    · exact block11235.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([559412995546398808367, 11807989206931601155, 883098675065093570, 75986879942880320, 3125778961213944, 16130562899671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11212.2.1
    · exact block11231.2.1
    · exact block11232.2.1
    · exact block11233.2.1
    · exact block11234.2.1
    · exact block11235.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([559448538745493942483, 11839262388346273544, 893107878580083354, 76895017897272411, 3160553846472961, 16190898607853] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11212.2.2
    · exact block11231.2.2
    · exact block11232.2.2
    · exact block11233.2.2
    · exact block11234.2.2
    · exact block11235.2.2


theorem block11236 : Check 12 4 (many cos48 48 13 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    19300053143137574460 19450131702717725872 19602271610524990212 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10505590675419184500, 890493975707454933, 66731318177960918, 2154824843032437, 289425665655] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11237.1
    · exact block11238.1
    · exact block11239.1
    · exact block11240.1
    · exact block11241.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10560160320915435936, 900139796721948755, 67468163531621977, 2175389066760603, 289570714572] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11237.2.1
    · exact block11238.2.1
    · exact block11239.2.1
    · exact block11240.2.1
    · exact block11241.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10615690038138351204, 909897492826929623, 68213338185048715, 2196152433645436, 289715836182] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11237.2.2
    · exact block11238.2.2
    · exact block11239.2.2
    · exact block11240.2.2
    · exact block11241.2.2


theorem block11210 : Check 13 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    964712066709240362423 967394558906959291741 970277434280362186763 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([718496459186795186543, 19300053143137574460, 1233156736231317582, 47881718981882251, 642830117164621, 213834809155570] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11211.1
    · exact block11236.1
    · exact block11242.1
    · exact block11243.1
    · exact block11244.1
    · exact block11245.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([719146363508658893309, 19450131702717725872, 1245625138622530046, 48298013019226405, 641020330545088, 210942445006826] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11211.2.1
    · exact block11236.2.1
    · exact block11242.2.1
    · exact block11243.2.1
    · exact block11244.2.1
    · exact block11245.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([719970441620415093139, 19602271610524990212, 1258225827202080678, 48718064889840694, 639242761456868, 208089203442482] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11211.2.2
    · exact block11236.2.2
    · exact block11242.2.2
    · exact block11243.2.2
    · exact block11244.2.2
    · exact block11245.2.2


theorem block11247 : Check 12 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    17445423583062306343 17586729666176128422 17729685227808124007 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([9454917199731850695, 832368102068055716, 53765499580069794, 1282259382236731, 9829789547467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11248.1
    · exact block11249.1
    · exact block11250.1
    · exact block11251.1
    · exact block11252.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([9516806349553078054, 840672124199023368, 54293358816944864, 1292152916270642, 9801131470384] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11248.2.1
    · exact block11249.2.1
    · exact block11250.2.1
    · exact block11251.2.1
    · exact block11252.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([9579512720246926127, 849064013356212909, 54826503001654734, 1302123992521177, 9772556943958] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11248.2.2
    · exact block11249.2.2
    · exact block11250.2.2
    · exact block11251.2.2
    · exact block11252.2.2


theorem block11246 : Check 13 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    26712538378909351279 26935639180702248526 27161168570116762231 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([17445423583062306343, 1053867658990473915, 33455825043980620, 868654986981691, 339797705269039] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11247.1
    · exact block11253.1
    · exact block11254.1
    · exact block11255.1
    · exact block11256.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([17586729666176128422, 1063434072788941523, 33690775134537730, 859815719893000, 334014121819150] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11247.2.1
    · exact block11253.2.1
    · exact block11254.2.1
    · exact block11255.2.1
    · exact block11256.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([17729685227808124007, 1073091489287931209, 33927647055709599, 851082343972510, 328328978814866] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11247.2.2
    · exact block11253.2.2
    · exact block11254.2.2
    · exact block11255.2.2
    · exact block11256.2.2


theorem block11209 : Check 14 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    1275542925555826606781 1280710508880493305833 1286106223217586099393 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([964712066709240362423, 26712538378909351279, 1018088500883507772, 30705578453229731, 6155603499888682, 1032514559467114] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11210.1
    · exact block11246.1
    · exact block11257.1
    · exact block11258.1
    · exact block11259.1
    · exact block11260.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([967394558906959291741, 26935639180702248526, 1025203581566073224, 30457714750361830, 6034141676595656, 1002074678500031] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11210.2.1
    · exact block11246.2.1
    · exact block11257.2.1
    · exact block11258.2.1
    · exact block11259.2.1
    · exact block11260.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([970277434280362186763, 27161168570116762231, 1032388211670521530, 30215330405958195, 5915341327454535, 972532205075335] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11210.2.2
    · exact block11246.2.2
    · exact block11257.2.2
    · exact block11258.2.2
    · exact block11259.2.2
    · exact block11260.2.2


theorem block11263 : Check 12 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    14981481769941722295 15096948313703638900 15213584650235706500 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([8315960990133151407, 712683822352542638, 39269863248099421, 651600496688241, 45141696238748] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11264.1
    · exact block11265.1
    · exact block11266.1
    · exact block11267.1
    · exact block11268.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([8372680058495894388, 719023899963077751, 39599766673663061, 655152917842148, 44860122766269] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11264.2.1
    · exact block11265.2.1
    · exact block11266.2.1
    · exact block11267.2.1
    · exact block11268.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([8430024712639906692, 725423447818638412, 39932492416435062, 658726630072001, 44580305621687] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11264.2.2
    · exact block11265.2.2
    · exact block11266.2.2
    · exact block11267.2.2
    · exact block11268.2.2


theorem block11262 : Check 13 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    22151011197575250263 22319665089030268372 22489954863368990820 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([14981481769941722295, 823199053239687498, 21977541728407504, 1526578996537787, 476592021564919] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11263.1
    · exact block11269.1
    · exact block11270.1
    · exact block11271.1
    · exact block11272.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([15096948313703638900, 829667552780283176, 22070594082094458, 1506565364650596, 467000215329875] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11263.2.1
    · exact block11269.2.1
    · exact block11270.2.1
    · exact block11271.2.1
    · exact block11272.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([15213584650235706500, 836189807374209537, 22164639099094997, 1486837266501188, 457601452080630] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11263.2.2
    · exact block11269.2.2
    · exact block11270.2.2
    · exact block11271.2.2
    · exact block11272.2.2


theorem block11261 : Check 14 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    29507565840906431287 29685773447054839916 29866403421283035428 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([22151011197575250263, 771506558724469081, 37314702202612193, 8435694601156412, 1187943339733160] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11262.1
    · exact block11273.1
    · exact block11274.1
    · exact block11275.1
    · exact block11276.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([22319665089030268372, 775038774238037246, 36800321108310553, 8255742622559707, 1150418349931855] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11262.2.1
    · exact block11273.2.1
    · exact block11274.2.1
    · exact block11275.2.1
    · exact block11276.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([22489954863368990820, 778619814247472258, 36295985260335382, 8080035574219230, 1114078706950126] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11262.2.2
    · exact block11273.2.2
    · exact block11274.2.2
    · exact block11275.2.2
    · exact block11276.2.2


theorem block11208 : Check 15 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    1625015905086595608219 1631367202024878206593 1637987433404430434449 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([1275542925555826606781, 29507565840906431287, 1052300450161261087, 134030078434834051, 19179003234492621, 1518018178378479] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11209.1
    · exact block11261.1
    · exact block11277.1
    · exact block11278.1
    · exact block11279.1
    · exact block11280.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([1280710508880493305833, 29685773447054839916, 1044167939463469314, 131160205688000843, 18657237573413470, 1463926074518250] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11209.2.1
    · exact block11261.2.1
    · exact block11277.2.1
    · exact block11278.2.1
    · exact block11279.2.1
    · exact block11280.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([1286106223217586099393, 29866403421283035428, 1036277222990714331, 128360732957481555, 18150650640486140, 1411761454624748] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11209.2.2
    · exact block11261.2.2
    · exact block11277.2.2
    · exact block11278.2.2
    · exact block11279.2.2
    · exact block11280.2.2


theorem block11284 : Check 12 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    12176471619509490381 12260781274164435182 12345833781982813589 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7025613985500542469, 563675309652119796, 26204109641398883, 343121118360440, 98540600680142] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11285.1
    · exact block11286.1
    · exact block11287.1
    · exact block11288.1
    · exact block11289.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7070753037683971534, 568027526989511232, 26385647008506580, 343448478407078, 97633815699336] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11285.2.1
    · exact block11286.2.1
    · exact block11287.2.1
    · exact block11288.2.1
    · exact block11289.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7116321312615183301, 572415047149991044, 26568470278515520, 343782483810951, 96735375086189] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11285.2.2
    · exact block11286.2.2
    · exact block11287.2.2
    · exact block11288.2.2
    · exact block11289.2.2


theorem block11283 : Check 13 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    17397351799342330557 17511020248246162190 17625702087945429429 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([12176471619509490381, 595023565299939818, 15480646848363040, 2485058206067574, 602141904902894] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11284.1
    · exact block11290.1
    · exact block11291.1
    · exact block11292.1
    · exact block11293.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([12260781274164435182, 598896285308237407, 15470236191823895, 2448950750461691, 588537437330010] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11284.2.1
    · exact block11290.2.1
    · exact block11291.2.1
    · exact block11292.2.1
    · exact block11293.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([12345833781982813589, 602797076777645060, 15460758483200486, 2413426333661193, 575240341717845] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11284.2.2
    · exact block11290.2.2
    · exact block11291.2.2
    · exact block11292.2.2
    · exact block11293.2.2


theorem block11282 : Check 14 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    23613942636180602837 23703944124313681310 23795926452142620173 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([17397351799342330557, 583519837335486228, 49604839967114901, 10544451431738026, 1280845820500500] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11283.1
    · exact block11294.1
    · exact block11295.1
    · exact block11296.1
    · exact block11297.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([17511020248246162190, 584046065280938670, 48788128696895198, 10306828398330613, 1238859771746587] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11283.2.1
    · exact block11294.2.1
    · exact block11295.2.1
    · exact block11296.2.1
    · exact block11297.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([17625702087945429429, 584618290298195824, 47987654124340355, 10075073201788571, 1198250023138835] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11283.2.2
    · exact block11294.2.2
    · exact block11295.2.2
    · exact block11296.2.2
    · exact block11297.2.2


theorem block11281 : Check 15 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    37054212439189230941 36925403848224486990 36803993252452438461 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([23613942636180602837, 1093698179957027803, 166655547496840698, 20873536059376941, 1437379345510426] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11282.1
    · exact block11298.1
    · exact block11299.1
    · exact block11300.1
    · exact block11301.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([23703944124313681310, 1079652443292698289, 163020638218626079, 20298269236700883, 1387515296735326] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11282.2.1
    · exact block11298.2.1
    · exact block11299.2.1
    · exact block11300.2.1
    · exact block11301.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 16 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([23795926452142620173, 1065942656554529383, 159475942857527859, 19739775688420121, 1339381078966921] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11282.2.2
    · exact block11298.2.2
    · exact block11299.2.2
    · exact block11300.2.2
    · exact block11301.2.2


theorem block11207 : Check 16 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    2133053972421850705725 2135267988658753556205 2137895929733997136123 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([1625015905086595608219, 37054212439189230941, 2734079616360815470, 327672135495960065, 23727770680194390, 648931088681653] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11208.1
    · exact block11281.1
    · exact block11302.1
    · exact block11303.1
    · exact block11304.1
    · exact block11305.1
  · refine merge cos48 48 (charge 2240 4 2) 15 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([1631367202024878206593, 36925403848224486990, 2679580058558749844, 319943876271517802, 23096959490946344, 633717133854821] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11208.2.1
    · exact block11281.2.1
    · exact block11302.2.1
    · exact block11303.2.1
    · exact block11304.2.1
    · exact block11305.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([1637987433404430434449, 36803993252452438461, 2626420223152637071, 312416050706086583, 22483341334743834, 618859864700027] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11208.2.2
    · exact block11281.2.2
    · exact block11302.2.2
    · exact block11303.2.2
    · exact block11304.2.2
    · exact block11305.2.2


theorem block11310 : Check 12 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    9476139364725483060 9532843940465922193 9589984666744152891 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5716081022016705524, 419309363555316803, 16365930671980553, 321544983757985, 156978666153395] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11311.1
    · exact block11312.1
    · exact block11313.1
    · exact block11314.1
    · exact block11315.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5748666923650780257, 422066583770536835, 16455380062907705, 319771970539576, 155157630237244] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11311.2.1
    · exact block11312.2.1
    · exact block11313.2.1
    · exact block11314.2.1
    · exact block11315.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5781523514054724443, 424842823845639864, 16545350234067746, 318013524931326, 153357719305075] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11311.2.2
    · exact block11312.2.2
    · exact block11313.2.2
    · exact block11314.2.2
    · exact block11315.2.2


theorem block11309 : Check 13 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    13208691763135295572 13277628571039429009 13347187117468659811 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([9476139364725483060, 409544373440347025, 13868264304911315, 3507379661239924, 695182400592949] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11310.1
    · exact block11316.1
    · exact block11317.1
    · exact block11318.1
    · exact block11319.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([9532843940465922193, 411597206960763919, 13777578213337627, 3452874164144653, 678320282166470] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11310.2.1
    · exact block11316.2.1
    · exact block11317.2.1
    · exact block11318.2.1
    · exact block11319.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([9589984666744152891, 413664210019549875, 13688366322131520, 3399315755751925, 661867165805615] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11310.2.2
    · exact block11316.2.2
    · exact block11317.2.2
    · exact block11318.2.2
    · exact block11319.2.2


theorem block11308 : Check 14 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    18953933398283319036 18972281482052710353 18992486733501058979 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([13208691763135295572, 475271221699291955, 63990410914300238, 12081159636779047, 1294055702097038] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11309.1
    · exact block11320.1
    · exact block11321.1
    · exact block11322.1
    · exact block11323.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([13277628571039429009, 473481853708835753, 62880760627911903, 11801158518325088, 1251422105394177] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11309.2.1
    · exact block11320.2.1
    · exact block11321.2.1
    · exact block11322.2.1
    · exact block11323.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([13347187117468659811, 471748530049456996, 61793581602278706, 11528197735325778, 1210193103226835] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11309.2.2
    · exact block11320.2.2
    · exact block11321.2.2
    · exact block11322.2.2
    · exact block11323.2.2


theorem block11307 : Check 15 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    33849058704032845884 33597209142271065249 33353573021443855203 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([18953933398283319036, 1199814867585490857, 191642220406975089, 21157714732499292, 1259137741138782] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11308.1
    · exact block11324.1
    · exact block11325.1
    · exact block11326.1
    · exact block11327.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([18972281482052710353, 1180868375276316486, 187491729700118964, 20583993917625904, 1218208740058684] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11308.2.1
    · exact block11324.2.1
    · exact block11325.2.1
    · exact block11326.2.1
    · exact block11327.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([18992486733501058979, 1162343537572745507, 183442913458149627, 20026571931489334, 1178610159848902] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11308.2.2
    · exact block11324.2.2
    · exact block11325.2.2
    · exact block11326.2.2
    · exact block11327.2.2


theorem block11306 : Check 16 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    67115252202065589468 66168688929715013465 65247014395670839627 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([33849058704032845884, 3055928390257068166, 339126979587275580, 21053471616132498, 375485885334025] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11307.1
    · exact block11328.1
    · exact block11329.1
    · exact block11330.1
    · exact block11331.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([33597209142271065249, 2994291963857048683, 331424800581597870, 20532766670452830, 368770573419957] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11307.2.1
    · exact block11328.2.1
    · exact block11329.2.1
    · exact block11330.2.1
    · exact block11331.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 17 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([33353573021443855203, 2934115433980685567, 323913219877184306, 20025181861367571, 362175360332142] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11307.2.2
    · exact block11328.2.2
    · exact block11329.2.2
    · exact block11330.2.2
    · exact block11331.2.2


theorem block11206 : Check 17 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    3060693173651942789845 3048177492688600096783 3036444504444181385569 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([2133053972421850705725, 67115252202065589468, 5628308156737733892, 381900796535810939, 9917718187151645, 277242565307095] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11207.1
    · exact block11306.1
    · exact block11332.1
    · exact block11333.1
    · exact block11334.1
    · exact block11335.1
  · refine merge cos48 48 (charge 2240 4 2) 16 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([2135267988658753556205, 66168688929715013465, 5512535308999818825, 374155788883255755, 9746610674763139, 281575251941919] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11207.2.1
    · exact block11306.2.1
    · exact block11332.2.1
    · exact block11333.2.1
    · exact block11334.2.1
    · exact block11335.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([2137895929733997136123, 65247014395670839627, 5399420137128344883, 366577399044177237, 9578526550553263, 285975648863058] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11207.2.2
    · exact block11306.2.2
    · exact block11332.2.2
    · exact block11333.2.2
    · exact block11334.2.2
    · exact block11335.2.2


theorem block11341 : Check 12 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    7242256967463832874 7278760670910420496 7315514117233259106 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([4565289417417376882, 302063066728391045, 10084706178579090, 472374269881810, 207130706075722] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11342.1
    · exact block11343.1
    · exact block11344.1
    · exact block11345.1
    · exact block11346.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([4587574435125172552, 303742405549171350, 10124397248716515, 468484046749029, 204372995419491] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11342.2.1
    · exact block11343.2.1
    · exact block11344.2.1
    · exact block11345.2.1
    · exact block11346.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([4610023855370560802, 305431561651518288, 10164300592132212, 464628825952617, 201652000555948] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11342.2.2
    · exact block11343.2.2
    · exact block11344.2.2
    · exact block11345.2.2
    · exact block11346.2.2


theorem block11340 : Check 13 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    10016471722876153170 10054114064944422928 10092174769707036274 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7242256967463832874, 281722829812997283, 15391253938408764, 4348822919515916, 742480560126399] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11341.1
    · exact block11347.1
    · exact block11348.1
    · exact block11349.1
    · exact block11350.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7278760670910420496, 282652398348674875, 15235027155884851, 4278485479872796, 723876259214846] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11341.2.1
    · exact block11347.2.1
    · exact block11348.2.1
    · exact block11349.2.1
    · exact block11350.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7315514117233259106, 283590304193296720, 15081046651807762, 4209415289921944, 705738125407182] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11341.2.2
    · exact block11347.2.2
    · exact block11348.2.2
    · exact block11349.2.2
    · exact block11350.2.2


theorem block11339 : Check 14 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    15733479706495117330 15701811831509570352 15672017405242539362 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10016471722876153170, 432472839481574690, 76183145114019186, 12786848673684767, 1228164216999602] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11340.1
    · exact block11351.1
    · exact block11352.1
    · exact block11353.1
    · exact block11354.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10054114064944422928, 429050075932615424, 74857655792216584, 12490430353165334, 1188728049358458] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11340.2.1
    · exact block11351.2.1
    · exact block11352.2.1
    · exact block11353.2.1
    · exact block11354.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10092174769707036274, 425696871732008994, 73558915052677702, 12201399052419859, 1150558171108175] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11340.2.2
    · exact block11351.2.2
    · exact block11352.2.2
    · exact block11353.2.2
    · exact block11354.2.2


theorem block11338 : Check 15 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    31753254949083345098 31425823602190133968 31106887277223348138 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([15733479706495117330, 1309763562692214976, 203564548553470567, 19997493146987262, 1012362191476373] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11339.1
    · exact block11355.1
    · exact block11356.1
    · exact block11357.1
    · exact block11358.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([15701811831509570352, 1287756486002872080, 199286818289462744, 19479730220485336, 982804790934398] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11339.2.1
    · exact block11355.2.1
    · exact block11356.2.1
    · exact block11357.2.1
    · exact block11358.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([15672017405242539362, 1266216859176459206, 195110030564239447, 18975890601057007, 954110362097761] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11339.2.2
    · exact block11355.2.2
    · exact block11356.2.2
    · exact block11357.2.2
    · exact block11358.2.2


theorem block11337 : Check 16 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    65871368031052494722 64862609514022129080 63877718616870534154 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([31753254949083345098, 3219786349513265581, 325476176997738584, 17066003330464566, 142620708902053] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11338.1
    · exact block11359.1
    · exact block11360.1
    · exact block11361.1
    · exact block11362.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([31425823602190133968, 3156928454711470612, 318545567473488651, 16687748821528162, 141043280475088] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11338.2.1
    · exact block11359.2.1
    · exact block11360.2.1
    · exact block11361.2.1
    · exact block11362.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([31106887277223348138, 3095480015626743035, 311774300332938839, 16318008558141479, 139483298886392] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11338.2.2
    · exact block11359.2.2
    · exact block11360.2.2
    · exact block11361.2.2
    · exact block11362.2.2


theorem block11336 : Check 17 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    118141957132710661306 116137194853025622912 114177236164739294378 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([65871368031052494722, 5525974663879655376, 326544640119711737, 6632791509689663, 841943714860792] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11337.1
    · exact block11363.1
    · exact block11364.1
    · exact block11365.1
    · exact block11366.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([64862609514022129080, 5419662192077202756, 320567051358300101, 6557452563847961, 865005483970913] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11337.2.1
    · exact block11363.2.1
    · exact block11364.2.1
    · exact block11365.2.1
    · exact block11366.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 18 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([63877718616870534154, 5315613401456168370, 314705016421371678, 6483461220612152, 888698940431508] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11337.2.2
    · exact block11363.2.2
    · exact block11364.2.2
    · exact block11365.2.2
    · exact block11366.2.2


theorem block11205 : Check 18 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    4541570664625647104025 4504338045125135721143 4468447088995491192605 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([3060693173651942789845, 118141957132710661306, 6931924629760931776, 248726075301908109, 25033378140254531, 8755568149606840] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11206.1
    · exact block11336.1
    · exact block11367.1
    · exact block11368.1
    · exact block11369.1
    · exact block11370.1
  · refine merge cos48 48 (charge 2240 4 2) 17 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([3048177492688600096783, 116137194853025622912, 6813936681020420117, 247622734246979967, 26445457371798101, 9552541748760785] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11206.2.1
    · exact block11336.2.1
    · exact block11367.2.1
    · exact block11368.2.1
    · exact block11369.2.1
    · exact block11370.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([3036444504444181385569, 114177236164739294378, 6698256008827700055, 246636014130242667, 27944943879473315, 10422059688486953] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11206.2.2
    · exact block11336.2.2
    · exact block11367.2.2
    · exact block11368.2.2
    · exact block11369.2.2
    · exact block11370.2.2


theorem block11377 : Check 12 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    5618718800985449856 5642293250264319862 5666016906362685542 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3680935758209524832, 219164930051447844, 6637287344214946, 666399513846033, 240245103756907] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11378.1
    · exact block11379.1
    · exact block11380.1
    · exact block11381.1
    · exact block11382.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3696103297416482510, 220202346510199679, 6652011669064024, 660439608292675, 236802077708609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11378.2.1
    · exact block11379.2.1
    · exact block11380.2.1
    · exact block11381.2.1
    · exact block11382.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3711372886240296102, 221244979660424967, 6666851050044127, 654538228825594, 233408394719478] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11378.2.2
    · exact block11379.2.2
    · exact block11380.2.2
    · exact block11381.2.2
    · exact block11382.2.2


theorem block11376 : Check 13 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    7852746330730739408 7870950715377824126 7889479427541223846 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5618718800985449856, 204880584882735848, 17825265789188998, 4852711073157680, 743107337613816] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11377.1
    · exact block11383.1
    · exact block11384.1
    · exact block11385.1
    · exact block11386.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5642293250264319862, 205175314565555891, 17621671793503892, 4773223511434812, 724479573690609] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11377.2.1
    · exact block11383.2.1
    · exact block11384.2.1
    · exact block11385.2.1
    · exact block11386.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5666016906362685542, 205476591772170928, 17420958749362590, 4695177402138325, 706318759252645] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11377.2.2
    · exact block11383.2.2
    · exact block11384.2.2
    · exact block11385.2.2
    · exact block11386.2.2


theorem block11375 : Check 14 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    13653938857562077752 13593471581910229694 13534858501734499686 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7852746330730739408, 422963172958586842, 83143395411685115, 12637947210703702, 1101958908730149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11376.1
    · exact block11387.1
    · exact block11388.1
    · exact block11389.1
    · exact block11390.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7870950715377824126, 418582763258374321, 81728609226339439, 12352422550230871, 1068413589117287] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11376.2.1
    · exact block11387.2.1
    · exact block11388.2.1
    · exact block11389.2.1
    · exact block11390.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([7889479427541223846, 414280534189095752, 80341650721450360, 12073779759931784, 1035889440492756] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11376.2.2
    · exact block11387.2.2
    · exact block11388.2.2
    · exact block11389.2.2
    · exact block11390.2.2


theorem block11374 : Check 15 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    30003425653060698856 29650367484242126094 29305326878070046790 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([13653938857562077752, 1368156372761151069, 201051697964328409, 17722468747026786, 742253897542099] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11375.1
    · exact block11391.1
    · exact block11392.1
    · exact block11393.1
    · exact block11394.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([13593471581910229694, 1345361682580009273, 197038924982286673, 17296553526553347, 723658079202185] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11375.2.1
    · exact block11391.2.1
    · exact block11392.2.1
    · exact block11393.2.1
    · exact block11394.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([13534858501734499686, 1323026584383783586, 193115381220808796, 16881190676337229, 705528145192249] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11375.2.2
    · exact block11391.2.2
    · exact block11392.2.2
    · exact block11393.2.2
    · exact block11394.2.2


theorem block11373 : Check 16 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    62813137026495776656 61849638494450539886 60906869639835099102 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([30003425653060698856, 3177721876941898072, 291012956015262865, 12606555577023767, 13477191801495] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11374.1
    · exact block11395.1
    · exact block11396.1
    · exact block11397.1
    · exact block11398.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([29650367484242126094, 3119379562184256301, 285348066641565961, 12364562944221484, 13431195105802] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11374.2.1
    · exact block11395.2.1
    · exact block11396.2.1
    · exact block11397.2.1
    · exact block11398.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([29305326878070046790, 3062253002358508050, 279801308158200027, 12127286919184074, 13385355393556] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11374.2.2
    · exact block11395.2.2
    · exact block11396.2.2
    · exact block11397.2.2
    · exact block11398.2.2


theorem block11372 : Check 17 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    109713010143426740136 107941069960478666678 106205410582251358158 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([62813137026495776656, 5063391262778214794, 258186397608047949, 5246608680714920, 1773624645576057] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11373.1
    · exact block11399.1
    · exact block11400.1
    · exact block11401.1
    · exact block11402.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([61849638494450539886, 4974417801992441488, 254081573113703839, 5269319191462246, 1844567577056930] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11373.2.1
    · exact block11399.2.1
    · exact block11400.2.1
    · exact block11401.2.1
    · exact block11402.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([60906869639835099102, 4887166266728977387, 250046654888450201, 5293672530113233, 1918348143625730] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11373.2.2
    · exact block11399.2.2
    · exact block11400.2.2
    · exact block11401.2.2
    · exact block11402.2.2


theorem block11371 : Check 18 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    164417172890917735760 162144824785060815822 159938242031850320590 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([109713010143426740136, 5955059692242676373, 228478319520787292, 43014833354666163, 12733179606335776] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11372.1
    · exact block11403.1
    · exact block11404.1
    · exact block11405.1
    · exact block11406.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([107941069960478666678, 5869435760603226021, 231314498544539412, 45950778213754978, 14143491990452237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11372.2.1
    · exact block11403.2.1
    · exact block11404.2.1
    · exact block11405.2.1
    · exact block11406.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 19 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([106205410582251358158, 5785526016732268820, 234407267903712342, 49109023209934360, 15710008958363509] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11372.2.2
    · exact block11403.2.2
    · exact block11404.2.2
    · exact block11405.2.2
    · exact block11406.2.2


theorem block11204 : Check 19 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    6580269790621120940665 6532835758870270500107 6489064107688411258577 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([4541570664625647104025, 164417172890917735760, 7559266305773416420, 904147570564762105, 230414512775466451, 43493068379423055] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11205.1
    · exact block11371.1
    · exact block11407.1
    · exact block11408.1
    · exact block11409.1
    · exact block11410.1
  · refine merge cos48 48 (charge 2240 4 2) 18 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([4504338045125135721143, 162144824785060815822, 7650651811580255247, 981295915628036133, 260376214446482218, 52800719542341962] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11205.2.1
    · exact block11371.2.1
    · exact block11407.2.1
    · exact block11408.2.1
    · exact block11409.2.1
    · exact block11410.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([4468447088995491192605, 159938242031850320590, 7756245802127951997, 1066873651914464263, 294795831964209601, 64100236843902221] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11205.2.2
    · exact block11371.2.2
    · exact block11407.2.2
    · exact block11408.2.2
    · exact block11409.2.2
    · exact block11410.2.2


theorem block11418 : Check 12 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    4558235662828872881 4574305383584680847 4590473714538037831 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3074461774674568257, 166828441282484920, 4959001401897916, 814328449631730, 254488366291245] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11419.1
    · exact block11420.1
    · exact block11421.1
    · exact block11422.1
    · exact block11423.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3085270433502756815, 167515674848532123, 4961555055926443, 806889461577314, 250735448809898] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11419.2.1
    · exact block11420.2.1
    · exact block11421.2.1
    · exact block11422.2.1
    · exact block11423.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3096147540383031335, 168205981708977146, 4964203303603296, 799526099761451, 247037875271487] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11419.2.2
    · exact block11420.2.2
    · exact block11421.2.2
    · exact block11422.2.2
    · exact block11423.2.2


theorem block11417 : Check 13 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    6501425805798067817 6508897968592782775 6516646538995981831 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([4558235662828872881, 162779971378114902, 19571240268015901, 4997329342626067, 707879159241247] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11418.1
    · exact block11424.1
    · exact block11425.1
    · exact block11426.1
    · exact block11427.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([4574305383584680847, 162745799491702117, 19343897604649090, 4916367746441157, 690554917299363] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11418.2.1
    · exact block11424.2.1
    · exact block11425.2.1
    · exact block11426.2.1
    · exact block11427.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([4590473714538037831, 162717741606687850, 19119716922824086, 4836850340897495, 673654659246456] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11418.2.2
    · exact block11424.2.2
    · exact block11425.2.2
    · exact block11426.2.2
    · exact block11427.2.2


theorem block11416 : Check 14 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    12263451589210190185 12191501519873672903 12121278562168400359 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([6501425805798067817, 418355813445393357, 84213416097401673, 11841183966114871, 946212662228718] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11417.1
    · exact block11428.1
    · exact block11429.1
    · exact block11430.1
    · exact block11431.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([6508897968592782775, 413637482046645263, 82835242669548595, 11585812830095968, 919491267218173] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11417.2.1
    · exact block11428.2.1
    · exact block11429.2.1
    · exact block11430.2.1
    · exact block11431.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([6516646538995981831, 408997700123753924, 81483042907640828, 11336281265333610, 893524494270734] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11417.2.2
    · exact block11428.2.2
    · exact block11429.2.2
    · exact block11430.2.2
    · exact block11431.2.2


theorem block11415 : Check 15 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    28064751516416894721 27725740722531005119 27393691028690341319 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([12263451589210190185, 1353055167797343121, 187160315639566728, 14908843108733443, 495501874930495] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11416.1
    · exact block11432.1
    · exact block11433.1
    · exact block11434.1
    · exact block11435.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([12191501519873672903, 1331456825147284168, 183672500021877413, 14583725976488822, 485335606647416] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11416.2.1
    · exact block11432.2.1
    · exact block11433.2.1
    · exact block11434.2.1
    · exact block11435.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([12121278562168400359, 1310267639369711532, 180256555275989244, 14265874318967777, 475377920846124] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11416.2.2
    · exact block11432.2.2
    · exact block11433.2.2
    · exact block11434.2.2
    · exact block11435.2.2


theorem block11414 : Check 16 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    57892254236664823481 57044736148827973751 56213826257769512375 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([28064751516416894721, 2957780316711294105, 245440593603343676, 8572676022956677, 22519208919627] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11415.1
    · exact block11436.1
    · exact block11437.1
    · exact block11438.1
    · exact block11439.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([27725740722531005119, 2907621913143581063, 241157435004953860, 8433743055395851, 22618953547516] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11415.2.1
    · exact block11436.2.1
    · exact block11437.2.1
    · exact block11438.2.1
    · exact block11439.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([27393691028690341319, 2858421462682133451, 236953876714710197, 8297093132170287, 22719139975596] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11415.2.2
    · exact block11436.2.2
    · exact block11437.2.2
    · exact block11438.2.2
    · exact block11439.2.2


theorem block11413 : Check 17 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    97811075578219405617 96359246686703238559 94934890863571381423 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([57892254236664823481, 4377275433652108644, 193512919499320967, 6496528921020318, 3026179930084975] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11414.1
    · exact block11440.1
    · exact block11441.1
    · exact block11442.1
    · exact block11443.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([57044736148827973751, 4308210390701426106, 191029639408309235, 6661006177718307, 3185241798590531] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11414.2.1
    · exact block11440.2.1
    · exact block11441.2.1
    · exact block11442.2.1
    · exact block11443.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([56213826257769512375, 4240344181620315914, 188586060995913201, 6831345646062228, 3352664266464601] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11414.2.2
    · exact block11440.2.2
    · exact block11441.2.2
    · exact block11442.2.2
    · exact block11443.2.2


theorem block11412 : Check 18 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    145636201555687867417 144184369696103293719 142806241754850698999 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([97811075578219405617, 4922094675656878341, 250690465638839222, 67347093088458185, 17293151128164489] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11413.1
    · exact block11444.1
    · exact block11445.1
    · exact block11446.1
    · exact block11447.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([96359246686703238559, 4870799684074410191, 259206152575991650, 72658188257193935, 19544740671923007] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11413.2.1
    · exact block11444.2.1
    · exact block11445.2.1
    · exact block11446.2.1
    · exact block11447.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([94934890863571381423, 4821007683641898995, 268321327767544190, 78442053644719930, 22089489943251706] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11413.2.2
    · exact block11444.2.2
    · exact block11445.2.2
    · exact block11446.2.2
    · exact block11447.2.2


theorem block11411 : Check 19 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    249622679220918885585 254939308456986463511 261233016913595319535 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([145636201555687867417, 7709152471725434252, 1308275446211378403, 313572756130523732, 55019936636106441] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11412.1
    · exact block11448.1
    · exact block11449.1
    · exact block11450.1
    · exact block11451.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([144184369696103293719, 7957934291408153048, 1437077342656719800, 359588462178111793, 68423588509818302] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11412.2.1
    · exact block11448.2.1
    · exact block11449.2.1
    · exact block11450.2.1
    · exact block11451.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 20 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([142806241754850698999, 8234515363817329598, 1581725704412816215, 413367322582438336, 85092563728772990] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11412.2.2
    · exact block11448.2.2
    · exact block11449.2.2
    · exact block11450.2.2
    · exact block11451.2.2


theorem block11203 : Check 20 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    10601244599812188476315 10802580025730010724313 11053756805689504109639 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([6580269790621120940665, 249622679220918885585, 25739776353339748473, 5215709902176817615, 921755096168306710, 129992593146212340] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11204.1
    · exact block11411.1
    · exact block11452.1
    · exact block11453.1
    · exact block11454.1
    · exact block11455.1
  · refine merge cos48 48 (charge 2240 4 2) 19 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([6532835758870270500107, 254939308456986463511, 28458449203391113311, 6058182442019900961, 1144350233951835034, 181581252390380533] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11204.2.1
    · exact block11411.2.1
    · exact block11452.2.1
    · exact block11453.2.1
    · exact block11454.2.1
    · exact block11455.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([6489064107688411258577, 261233016913595319535, 31603793087180748330, 7072272696207753036, 1428905048189814709, 253643307065759466] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11204.2.2
    · exact block11411.2.2
    · exact block11452.2.2
    · exact block11453.2.2
    · exact block11454.2.2
    · exact block11455.2.2


theorem block11464 : Check 12 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    3925124362478387171 3937183152866212659 3949315728416217133 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([2697068279864661819, 136900438152866408, 4183770627179017, 886769470217986, 254091205720133] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11465.1
    · exact block11466.1
    · exact block11467.1
    · exact block11468.1
    · exact block11469.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([2705453730872889291, 137408479855137218, 4180742513370717, 878694064237073, 250347048483880] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11465.2.1
    · exact block11466.2.1
    · exact block11467.2.1
    · exact block11468.2.1
    · exact block11469.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([2713890405954411837, 137918625227889478, 4177806691738050, 870700969544667, 246658063221683] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11465.2.2
    · exact block11466.2.2
    · exact block11467.2.2
    · exact block11468.2.2
    · exact block11469.2.2


theorem block11463 : Check 13 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    5698071964079475347 5700466486671392835 5703104359437646757 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3925124362478387171, 140464705408168717, 20110975031175101, 4877892103565102, 654625642090797] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11464.1
    · exact block11470.1
    · exact block11471.1
    · exact block11472.1
    · exact block11473.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3937183152866212659, 140283884325357247, 19881412824295925, 4800967587730374, 639211788240502] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11464.2.1
    · exact block11470.2.1
    · exact block11471.2.1
    · exact block11472.2.1
    · exact block11473.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3949315728416217133, 140108892388765589, 19654956956506704, 4725373469898722, 624160869899057] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11464.2.2
    · exact block11470.2.2
    · exact block11471.2.2
    · exact block11472.2.2
    · exact block11473.2.2


theorem block11462 : Check 14 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    11245655075531772459 11173548690128539939 11102967444192721557 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5698071964079475347, 406052735602725488, 80949742280820491, 10739603515637394, 793756211900301] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11463.1
    · exact block11474.1
    · exact block11475.1
    · exact block11476.1
    · exact block11477.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5700466486671392835, 401443192191408049, 79687061168653315, 10521124611603274, 773200644181149] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11463.2.1
    · exact block11474.2.1
    · exact block11475.2.1
    · exact block11476.2.1
    · exact block11477.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5703104359437646757, 396906257309701822, 78446976076143624, 10307336316425588, 753177395274652] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11463.2.2
    · exact block11474.2.2
    · exact block11475.2.2
    · exact block11476.2.2
    · exact block11477.2.2


theorem block11461 : Check 15 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    25911934693310787915 25608197585315626779 25310191334656487597 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([11245655075531772459, 1280600318584445283, 167791617846459993, 12174944409937405, 305001229401025] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11462.1
    · exact block11478.1
    · exact block11479.1
    · exact block11480.1
    · exact block11481.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([11173548690128539939, 1261292092488043054, 164897223496424245, 11936796894912544, 300080670709945] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11462.2.1
    · exact block11478.2.1
    · exact block11479.2.1
    · exact block11480.2.1
    · exact block11481.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([11102967444192721557, 1242325836919731130, 162057686418395361, 11703402785778152, 295239494970467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11462.2.2
    · exact block11478.2.2
    · exact block11479.2.2
    · exact block11480.2.2
    · exact block11481.2.2


theorem block11460 : Check 16 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    52060634127273991507 51350748110731508403 50653589855520199357 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([25911934693310787915, 2645993161921624525, 199980013497612428, 5585436389475151, 156240636519018] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11461.1
    · exact block11482.1
    · exact block11483.1
    · exact block11484.1
    · exact block11485.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([25608197585315626779, 2604829003234979958, 196876835072881947, 5510791765904847, 158070079870008] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11461.2.1
    · exact block11482.2.1
    · exact block11483.2.1
    · exact block11484.2.1
    · exact block11485.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([25310191334656487597, 2564382104175489286, 193824740108099956, 5437162179829840, 159920944427728] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11461.2.2
    · exact block11482.2.2
    · exact block11483.2.2
    · exact block11484.2.2
    · exact block11485.2.2


theorem block11459 : Check 17 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    85180743853514741363 84047663875415431731 82935204006074855957 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([52060634127273991507, 3655212032116402590, 145123914802407090, 10137499159202705, 4439971309829526] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11460.1
    · exact block11486.1
    · exact block11487.1
    · exact block11488.1
    · exact block11489.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([51350748110731508403, 3603866292945267305, 143904936333003491, 10521250082474839, 4724184155656641] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11460.2.1
    · exact block11486.2.1
    · exact block11487.2.1
    · exact block11488.2.1
    · exact block11489.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([50653589855520199357, 3553321575813453580, 142714078384254537, 10921194401309711, 5026590123938020] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11460.2.2
    · exact block11486.2.2
    · exact block11487.2.2
    · exact block11488.2.2
    · exact block11489.2.2


theorem block11458 : Check 18 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    128818627129476275227 128243849030644456715 127767875157483521445 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([85180743853514741363, 4085808943198573177, 314929980743285202, 95061710727512133, 21944840578357209] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11459.1
    · exact block11490.1
    · exact block11491.1
    · exact block11492.1
    · exact block11493.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([84047663875415431731, 4067323623575458069, 330994223985242140, 103459968343790809, 25188487748640199] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11459.2.1
    · exact block11490.2.1
    · exact block11491.2.1
    · exact block11492.2.1
    · exact block11493.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([82935204006074855957, 4050690572624326668, 348250000826152428, 112705041959316306, 28911575493017005] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11459.2.2
    · exact block11490.2.2
    · exact block11491.2.2
    · exact block11492.2.2
    · exact block11493.2.2


theorem block11457 : Check 19 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    253441041186155380163 263399186432098034299 274935160185009888293 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([128818627129476275227, 8505305692335934819, 1780492049890349564, 399560016949395512, 66389923640161279] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11458.1
    · exact block11494.1
    · exact block11495.1
    · exact block11496.1
    · exact block11497.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([128243849030644456715, 8948670800357562594, 1973332802655405500, 464263457239975772, 84347068949007508] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11458.2.1
    · exact block11494.2.1
    · exact block11495.2.1
    · exact block11496.2.1
    · exact block11497.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([127767875157483521445, 9440515317045835437, 2192298137596782141, 541044593357996738, 107161262586313522] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11458.2.2
    · exact block11494.2.2
    · exact block11495.2.2
    · exact block11496.2.2
    · exact block11497.2.2


theorem block11456 : Check 20 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    715645518232909856027 795938044012706904899 892802329500550388117 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([253441041186155380163, 32957969856592179397, 6673226275949409184, 1122698184101887798, 153559104998175671] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11457.1
    · exact block11498.1
    · exact block11499.1
    · exact block11500.1
    · exact block11501.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([263399186432098034299, 36923057238695240901, 7840962515303104496, 1419976676874946518, 220752852735884182] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11457.2.1
    · exact block11498.2.1
    · exact block11499.2.1
    · exact block11500.2.1
    · exact block11501.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 21 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([274935160185009888293, 41560504262473556389, 9268540991573725717, 1808142752719330596, 317348958185253277] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11457.2.2
    · exact block11498.2.2
    · exact block11499.2.2
    · exact block11500.2.2
    · exact block11501.2.2


theorem block11502 : Check 20 3 (many cos48 48 21 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    111214502554523505149 131938212111752229751 157964358933784056838 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([42753964209304298719, 8451928979081866549, 1358475016791271416, 180908033654093768] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11503.1
    · exact block11504.1
    · exact block11505.1
    · exact block11506.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([48438364076057997221, 10053612659958259603, 1752744244049919388, 268155143418205282] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11503.2.1
    · exact block11504.2.1
    · exact block11505.2.1
    · exact block11506.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([55166666558053981932, 12044291154324119225, 2279342652485924103, 397479202494283790] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11503.2.2
    · exact block11504.2.2
    · exact block11505.2.2
    · exact block11506.2.2


theorem block11202 : Check 21 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    23851303448756689087969 26145133205579989969791 29032930431965318406409 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([10601244599812188476315, 715645518232909856027, 111214502554523505149, 17990367613316494421, 2455396561842270500, 292575950680020367] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11203.1
    · exact block11456.1
    · exact block11502.1
    · exact block11507.1
    · exact block11508.1
    · exact block11509.1
  · refine merge cos48 48 (charge 2240 4 2) 20 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([10802580025730010724313, 795938044012706904899, 131938212111752229751, 22698106704877538773, 3429770750994307388, 481689336971041049] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11203.2.1
    · exact block11456.2.1
    · exact block11502.2.1
    · exact block11507.2.1
    · exact block11508.2.1
    · exact block11509.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([11053756805689504109639, 892802329500550388117, 157964358933784056838, 28988732204510075650, 4851251215970884954, 793040633764727930] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11203.2.2
    · exact block11456.2.2
    · exact block11502.2.2
    · exact block11507.2.2
    · exact block11508.2.2
    · exact block11509.2.2


theorem block11519 : Check 12 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    3580358507521711615 3590465523790052178 3600634307250915064 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([2484147536264110031, 121480611522282312, 3817115080585746, 900419408214292, 246368505151740] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11520.1
    · exact block11521.1
    · exact block11522.1
    · exact block11523.1
    · exact block11524.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([2491315170962801714, 121903039320494787, 3811939223382085, 892337610492132, 242793335398369] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11520.2.1
    · exact block11521.2.1
    · exact block11522.2.1
    · exact block11523.2.1
    · exact block11524.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([2498525587719261832, 122327140829533183, 3806853466431151, 884337154846473, 239270046622063] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11520.2.2
    · exact block11521.2.2
    · exact block11522.2.2
    · exact block11523.2.2
    · exact block11524.2.2


theorem block11518 : Check 13 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    5242552720599051607 5243067182883631978 5243799118613945648 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3580358507521711615, 128649267114958962, 19779555856847397, 4645597921800119, 601975130982935] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11519.1
    · exact block11525.1
    · exact block11526.1
    · exact block11527.1
    · exact block11528.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3590465523790052178, 128420562317436242, 19559751525505465, 4574659476426934, 588376293518551] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11519.2.1
    · exact block11525.2.1
    · exact block11526.2.1
    · exact block11527.2.1
    · exact block11528.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([3600634307250915064, 128197311535589556, 19342832075446219, 4504906085239878, 575084658745549] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11519.2.2
    · exact block11525.2.2
    · exact block11526.2.2
    · exact block11527.2.2
    · exact block11528.2.2


theorem block11517 : Check 14 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    10491886143284458871 10424609513830923778 10358656598404290952 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5242552720599051607, 388030693189023388, 76016019174008660, 9686639703119092, 670684156075086] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11518.1
    · exact block11529.1
    · exact block11530.1
    · exact block11531.1
    · exact block11532.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5243067182883631978, 383726667663800685, 74884706156964412, 9500650315731399, 654701985395979] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11518.2.1
    · exact block11529.2.1
    · exact block11530.2.1
    · exact block11531.2.1
    · exact block11532.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([5243799118613945648, 379487372957194235, 73772647229606174, 9318417249796321, 639100664297561] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11518.2.2
    · exact block11529.2.2
    · exact block11530.2.2
    · exact block11531.2.2
    · exact block11532.2.2


theorem block11516 : Check 15 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    23908663995894964063 23642659761646684682 23381345944151186000 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10491886143284458871, 1189000690178085902, 149248560162830345, 9996904453047652, 181621548772802] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11517.1
    · exact block11533.1
    · exact block11534.1
    · exact block11535.1
    · exact block11536.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10424609513830923778, 1172050454443673326, 146855112611471177, 9820444029180776, 179356291080076] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11517.2.1
    · exact block11533.2.1
    · exact block11534.2.1
    · exact block11535.2.1
    · exact block11536.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([10358656598404290952, 1155382397456230476, 144503638303885027, 9647154319318599, 177119286600964] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11517.2.2
    · exact block11533.2.2
    · exact block11534.2.2
    · exact block11535.2.2
    · exact block11536.2.2


theorem block11515 : Check 16 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    46713937790634850095 46122576164741533050 45541050558841634584 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([23908663995894964063, 2344291718633931993, 163485800887948473, 3801302223602306, 352447075149559] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11516.1
    · exact block11537.1
    · exact block11538.1
    · exact block11539.1
    · exact block11540.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([23642659761646684682, 2310595866384117878, 161209537950917112, 3761935809558374, 358663455876668] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11516.2.1
    · exact block11537.2.1
    · exact block11538.2.1
    · exact block11539.2.1
    · exact block11540.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([23381345944151186000, 2277440464316697816, 158966827353776973, 3723037874718242, 364989479702185] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11516.2.2
    · exact block11537.2.2
    · exact block11538.2.2
    · exact block11539.2.2
    · exact block11540.2.2


theorem block11514 : Check 17 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    74561190359140034647 73684097686066184842 72823565570257760424 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([46713937790634850095, 3059058378823960533, 116933125391802994, 14881601863561930, 5761204304765417] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11515.1
    · exact block11541.1
    · exact block11542.1
    · exact block11543.1
    · exact block11544.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([46122576164741533050, 3020675488132337153, 116662820350387967, 15540004488596351, 6183111513847508] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11515.2.1
    · exact block11541.2.1
    · exact block11542.2.1
    · exact block11543.2.1
    · exact block11544.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([45541050558841634584, 2982846299689118210, 116424866376095998, 16230411387873135, 6635916029058493] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11515.2.2
    · exact block11541.2.2
    · exact block11542.2.2
    · exact block11543.2.2
    · exact block11544.2.2


theorem block11513 : Check 18 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    116961503941259556631 117190498413820576274 117556061601645513488 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([74561190359140034647, 3562783063300599706, 400181303644448856, 121167198836210352, 26021714093076283] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11514.1
    · exact block11545.1
    · exact block11546.1
    · exact block11547.1
    · exact block11548.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([73684097686066184842, 3572901795407147889, 424575418423036896, 132800144606209713, 30235730934100750] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11514.2.1
    · exact block11545.2.1
    · exact block11546.2.1
    · exact block11547.2.1
    · exact block11548.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([72823565570257760424, 3585690652378547752, 450915383694400741, 145715212388668887, 35132175453521805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11514.2.2
    · exact block11545.2.2
    · exact block11546.2.2
    · exact block11547.2.2
    · exact block11548.2.2


theorem block11512 : Check 19 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    264583083553345836527 279173735101373032450 296020975667944156384 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([116961503941259556631, 9695441404888180287, 2234094104902911194, 475676385680735951, 76134094595463657] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11513.1
    · exact block11549.1
    · exact block11550.1
    · exact block11551.1
    · exact block11552.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([117190498413820576274, 10340505241032148327, 2492180729188150679, 558527677684724559, 98373223304279211] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11513.2.1
    · exact block11549.2.1
    · exact block11550.2.1
    · exact block11551.2.1
    · exact block11552.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([117556061601645513488, 11058407382658248080, 2787781612749448604, 658036256058968573, 127108506572431089] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11513.2.2
    · exact block11549.2.2
    · exact block11550.2.2
    · exact block11551.2.2
    · exact block11552.2.2


theorem block11511 : Check 20 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    821132487746300827783 926049990832219960434 1053646188160329507480 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([264583083553345836527, 40084354348222845898, 7983911321101402083, 1296332253297468210, 173629099701224460] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11512.1
    · exact block11553.1
    · exact block11554.1
    · exact block11555.1
    · exact block11556.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([279173735101373032450, 45294106603949118002, 9466304009574367228, 1663958101054494526, 255340464732834104] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11512.2.1
    · exact block11553.2.1
    · exact block11554.2.1
    · exact block11555.2.1
    · exact block11556.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([296020975667944156384, 51441203950954210927, 11300841542361211362, 2152102791326265327, 375505909102631283] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11512.2.2
    · exact block11553.2.2
    · exact block11554.2.2
    · exact block11555.2.2
    · exact block11556.2.2


theorem block11557 : Check 20 3 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start))))
    132770987348339513962 158941235257759523582 192225464376356385149 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start))))
      (fun i => ([52174458773923272818, 10037413596758514624, 1561537910685337996, 204199008205137181] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11558.1
    · exact block11559.1
    · exact block11560.1
    · exact block11561.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start))))
      (fun i => ([59562678871078539472, 12055947517000905693, 2046838369165034132, 310101356836892546] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11558.2.1
    · exact block11559.2.1
    · exact block11560.2.1
    · exact block11561.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 1 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start))))
      (fun i => ([68391233329950817669, 14597622292441751224, 2706756692121660166, 470927123286892268] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11558.2.2
    · exact block11559.2.2
    · exact block11560.2.2
    · exact block11561.2.2


theorem block11510 : Check 21 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    2480760995728139087751 2976452209355567915234 3623169872633987013136 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([821132487746300827783, 132770987348339513962, 20948959543041732232, 2794276398056618596, 329295964019298727] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11511.1
    · exact block11557.1
    · exact block11562.1
    · exact block11563.1
    · exact block11564.1
  · refine merge cos48 48 (charge 2240 4 2) 20 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([926049990832219960434, 158941235257759523582, 26771371394534515596, 3981989980877425144, 558483975272861702] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11511.2.1
    · exact block11557.2.1
    · exact block11562.2.1
    · exact block11563.2.1
    · exact block11564.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 4 (many cos48 48 22 1 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([1053646188160329507480, 192225464376356385149, 34684238019592532992, 5754477798769844239, 947185464496913563] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11511.2.2
    · exact block11557.2.2
    · exact block11562.2.2
    · exact block11563.2.2
    · exact block11564.2.2


theorem block11566 : Check 20 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    158077607078135046809 190971725820749381313 233367753015546081767 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([63618868637232345463, 11857217871855408133, 1789459209144180497, 230240087505010823] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11567.1
    · exact block11568.1
    · exact block11569.1
    · exact block11570.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([73153188019544712621, 14388298562150577040, 2384957895036307143, 358656460983190092] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11567.2.1
    · exact block11568.2.1
    · exact block11569.2.1
    · exact block11570.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([84660629855637964145, 17619277525105572505, 3210156802729702220, 558697047064781994] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11567.2.2
    · exact block11568.2.2
    · exact block11569.2.2
    · exact block11570.2.2


theorem block11565 : Check 21 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
    344956196361164499287 440491201720934382263 572883542167003853523 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([158077607078135046809, 24304783409237832371, 3173792654267208053, 370547122049495202] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11566.1
    · exact block11571.1
    · exact block11572.1
    · exact block11573.1
  · refine merge cos48 48 (charge 2240 4 2) 20 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([190971725820749381313, 31483106877909954099, 4619442312359331501, 648440860551662293] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11566.2.1
    · exact block11571.2.1
    · exact block11572.2.1
    · exact block11573.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 3 (many cos48 48 22 2 (many cos48 48 23 1 (many cos48 48 24 1 start)))
      (fun i => ([233367753015546081767, 41414520447178008094, 6829227238100364916, 1134742451398168025] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11566.2.2
    · exact block11571.2.2
    · exact block11572.2.2
    · exact block11573.2.2


theorem block11201 : Check 22 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
    66408344104481320348495 79109261009108322898955 96261443162099984279729 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 21 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([23851303448756689087969, 2480760995728139087751, 344956196361164499287, 44165038659001531950, 5013323901464286817, 528557473731090943] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11202.1
    · exact block11510.1
    · exact block11565.1
    · exact block11574.1
    · exact block11575.1
    · exact block11576.1
  · refine merge cos48 48 (charge 2240 4 2) 21 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([26145133205579989969791, 2976452209355567915234, 440491201720934382263, 61369920973948533476, 7968529668324302010, 1027549679795363982] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11202.2.1
    · exact block11510.2.1
    · exact block11565.2.1
    · exact block11574.2.1
    · exact block11575.2.1
    · exact block11576.2.1
  · refine merge cos48 48 (charge 2240 4 3) 21 5 (many cos48 48 23 1 (many cos48 48 24 1 start))
      (fun i => ([29032930431965318406409, 3623169872633987013136, 572883542167003853523, 87275842294098059094, 12943512637763391835, 1997622580178922710] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11202.2.2
    · exact block11510.2.2
    · exact block11565.2.2
    · exact block11574.2.2
    · exact block11575.2.2
    · exact block11576.2.2


theorem block11587 : Check 12 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    3417616355629991374 3426901989518939616 3436243995089676936 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([2380573115221008358, 114656636488031829, 3646139851279520, 889596169601101, 238482165424042] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11588.1
    · exact block11589.1
    · exact block11590.1
    · exact block11591.1
    · exact block11592.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([2387213251234232280, 115042859053918901, 3640389741221024, 881727563279112, 235076877444998] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11588.2.1
    · exact block11589.2.1
    · exact block11590.2.1
    · exact block11591.2.1
    · exact block11592.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([2393892421206860936, 115430578375814082, 3634726598051734, 873937034551044, 231720213589270] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11588.2.2
    · exact block11589.2.2
    · exact block11590.2.2
    · exact block11591.2.2
    · exact block11592.2.2


theorem block11586 : Check 13 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    5012999405920862462 5013075823454238384 5013352645981891120 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([3417616355629991374, 122835224559540444, 19228527252717750, 4443223344890983, 564590794550630] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11587.1
    · exact block11593.1
    · exact block11594.1
    · exact block11595.1
    · exact block11596.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([3426901989518939616, 122600271674732465, 19019529736380493, 4377099879046671, 552234420925859] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11587.2.1
    · exact block11593.2.1
    · exact block11594.2.1
    · exact block11595.2.1
    · exact block11596.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([3436243995089676936, 122370445422667974, 18813210878165459, 4312051589494130, 540148473192951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11587.2.2
    · exact block11593.2.2
    · exact block11594.2.2
    · exact block11595.2.2
    · exact block11596.2.2


theorem block11585 : Check 14 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    10015747998059015278 9953291428544101344 9892018480609392984 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([5012999405920862462, 372500606428666103, 71949290669497939, 8952497610983558, 592552568087475] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11586.1
    · exact block11597.1
    · exact block11598.1
    · exact block11599.1
    · exact block11600.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([5013075823454238384, 368472362557535160, 70914917504806450, 8787823603315498, 579270575508184] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11586.2.1
    · exact block11597.2.1
    · exact block11598.2.1
    · exact block11599.2.1
    · exact block11600.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([5013352645981891120, 364502798920177913, 69897513358832590, 8626329434365004, 566286297151017] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11586.2.2
    · exact block11597.2.2
    · exact block11598.2.2
    · exact block11599.2.2
    · exact block11600.2.2


theorem block11584 : Check 15 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    22502229576027931886 22263199433068229376 22028201170978017272 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([10015747998059015278, 1117005823729973570, 136344536384920666, 8633970754612936, 117440671463632] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11585.1
    · exact block11601.1
    · exact block11602.1
    · exact block11603.1
    · exact block11604.1
  · refine merge cos48 48 (charge 2240 4 2) 14 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([9953291428544101344, 1101723333252104409, 134270817167649757, 8492548269410363, 116261366410436] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11585.2.1
    · exact block11601.2.1
    · exact block11602.2.1
    · exact block11603.2.1
    · exact block11604.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([9892018480609392984, 1086684251557452425, 132231490249212075, 8353481545949615, 115093903595463] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11585.2.2
    · exact block11601.2.2
    · exact block11602.2.2
    · exact block11603.2.2
    · exact block11604.2.2


theorem block11583 : Check 16 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    43049566807193532742 42534701772046198960 42027981514459125096 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 15 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([22502229576027931886, 2133389008371127540, 140689070736888037, 2978938485283907, 522589686386414] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11584.1
    · exact block11605.1
    · exact block11606.1
    · exact block11607.1
    · exact block11608.1
  · refine merge cos48 48 (charge 2240 4 2) 15 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([22263199433068229376, 2104406731645245223, 138878092296139503, 2957278552349822, 533834814591589] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11584.2.1
    · exact block11605.2.1
    · exact block11606.2.1
    · exact block11607.2.1
    · exact block11608.2.1
  · refine merge cos48 48 (charge 2240 4 3) 15 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([22028201170978017272, 2075862892739106382, 137091788554239410, 2935910175129498, 545321916397937] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11584.2.2
    · exact block11605.2.2
    · exact block11606.2.2
    · exact block11607.2.2
    · exact block11608.2.2


theorem block11582 : Check 17 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    67727746069051576118 67012667950874427656 66312408521050065424 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 16 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([43049566807193532742, 2681607562228396505, 104781845178033017, 18851962674822513, 6705729635234907] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11583.1
    · exact block11609.1
    · exact block11610.1
    · exact block11611.1
    · exact block11612.1
  · refine merge cos48 48 (charge 2240 4 2) 16 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([42534701772046198960, 2650837057876397274, 105144676195788853, 19750165208605746, 7237012527670885] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11583.2.1
    · exact block11609.2.1
    · exact block11610.2.1
    · exact block11611.2.1
    · exact block11612.2.1
  · refine merge cos48 48 (charge 2240 4 3) 16 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([42027981514459125096, 2620497122316462430, 105550811255740211, 20695760931214900, 7810388007662439] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11583.2.2
    · exact block11609.2.2
    · exact block11610.2.2
    · exact block11611.2.2
    · exact block11612.2.2


theorem block11581 : Check 18 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    110558762673250968094 111366561473224550680 112346171318719752168 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 17 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([67727746069051576118, 3319002865903985140, 472495845648622011, 139933069540052526, 28827197257431360] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11582.1
    · exact block11613.1
    · exact block11614.1
    · exact block11615.1
    · exact block11616.1
  · refine merge cos48 48 (charge 2240 4 2) 17 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([67012667950874427656, 3349539297102778524, 503633560876998924, 154069116249087733, 33760122781819575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11582.2.1
    · exact block11613.2.1
    · exact block11614.2.1
    · exact block11615.2.1
    · exact block11616.2.1
  · refine merge cos48 48 (charge 2240 4 3) 17 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([66312408521050065424, 3383612395861887142, 537379436470609785, 169848824519053015, 39537173179391143] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11582.2.2
    · exact block11613.2.2
    · exact block11614.2.2
    · exact block11615.2.2
    · exact block11616.2.2


theorem block11580 : Check 19 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    276416239902427103662 294511281412549489312 315416937660851439528 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 18 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([110558762673250968094, 10759830411417941870, 2564423082475546694, 528396729469359372, 82749038462498753] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11581.1
    · exact block11617.1
    · exact block11618.1
    · exact block11619.1
    · exact block11620.1
  · refine merge cos48 48 (charge 2240 4 2) 18 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([111366561473224550680, 11561673375185829974, 2872225122228631585, 624642534802193012, 108085555667560276] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11581.2.1
    · exact block11617.2.1
    · exact block11618.2.1
    · exact block11619.2.1
    · exact block11620.2.1
  · refine merge cos48 48 (charge 2240 4 3) 18 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([112346171318719752168, 12456755401345473134, 3226726785455118498, 741137641129012911, 141179735269790324] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11581.2.2
    · exact block11617.2.2
    · exact block11618.2.2
    · exact block11619.2.2
    · exact block11620.2.2


theorem block11579 : Check 20 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    901293512432875116878 1024578207137078858848 1175338154402409038896 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([276416239902427103662, 45372175678724010841, 8901252496474454889, 1414826441010807781, 187210067057697510] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11580.1
    · exact block11621.1
    · exact block11622.1
    · exact block11623.1
    · exact block11624.1
  · refine merge cos48 48 (charge 2240 4 2) 19 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([294511281412549489312, 51519514244627891203, 10615495134765345383, 1833409430981822412, 279364171357477096] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11580.2.1
    · exact block11621.2.1
    · exact block11622.2.1
    · exact block11623.2.1
    · exact block11624.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([315416937660851439528, 58814368084288504813, 12753668449781366868, 2395254110620011717, 416881108291023818] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11580.2.2
    · exact block11621.2.2
    · exact block11622.2.2
    · exact block11623.2.2
    · exact block11624.2.2


theorem block11625 : Check 20 3 (many cos48 48 21 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
    148058679417370232074 178237087015185550934 216932046837188869326 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 21 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([59055013042709681936, 11140983414785877517, 1699838413129250735, 219963116049284527] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11626.1
    · exact block11627.1
    · exact block11628.1
    · exact block11629.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 21 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([67719786349204497200, 13465285771292255483, 2250939453607881627, 339289074366617664] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11626.2.1
    · exact block11627.2.1
    · exact block11628.2.1
    · exact block11629.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 21 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([78137177966872118466, 16416587681154862550, 3009047113476037580, 523347177709390575] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11626.2.2
    · exact block11627.2.2
    · exact block11628.2.2
    · exact block11629.2.2


theorem block11578 : Check 21 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    2739844753096196217494 3310776348679172072656 4061925935660292049760 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([901293512432875116878, 148058679417370232074, 22984813847283989545, 3024336384424646867, 354219292997174700] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11579.1
    · exact block11625.1
    · exact block11630.1
    · exact block11631.1
    · exact block11632.1
  · refine merge cos48 48 (charge 2240 4 2) 20 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([1024578207137078858848, 178237087015185550934, 29616462636382369846, 4365885941469942179, 612374501274611269] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11579.2.1
    · exact block11625.2.1
    · exact block11630.2.1
    · exact block11631.2.1
    · exact block11632.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([1175338154402409038896, 216932046837188869326, 38728001429393196700, 6397518701954382527, 1058673362024693412] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11579.2.2
    · exact block11625.2.2
    · exact block11630.2.2
    · exact block11631.2.2
    · exact block11632.2.2


theorem block11634 : Check 20 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
    175929492750746129161 213758240132422346115 262933070216142506151 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([71897052315834186621, 13119260348242852854, 1944491828131817960, 247872050984126237] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11635.1
    · exact block11636.1
    · exact block11637.1
    · exact block11638.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([83032771321706370411, 16025157375254388536, 2619544994160383740, 392498078658129951] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11635.2.1
    · exact block11636.2.1
    · exact block11637.2.1
    · exact block11638.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([96559370632841141963, 19767398306238087764, 3566436394867512717, 621509125932835625] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11635.2.2
    · exact block11636.2.2
    · exact block11637.2.2
    · exact block11638.2.2


theorem block11633 : Check 21 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
    379946907511422051633 488828173037494612977 641407224423396273085 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([175929492750746129161, 26608801715129294122, 3431329823519951959, 398580823457591779] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11634.1
    · exact block11639.1
    · exact block11640.1
    · exact block11641.1
  · refine merge cos48 48 (charge 2240 4 2) 20 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([213758240132422346115, 34769990705506884127, 5062998280851761751, 711751162726227636] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11634.2.1
    · exact block11639.2.1
    · exact block11640.2.1
    · exact block11641.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 3 (many cos48 48 22 1 (many cos48 48 23 2 (many cos48 48 24 1 start)))
      (fun i => ([262933070216142506151, 46192172349596753837, 7596104229386338178, 1270983669629648222] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11634.2.2
    · exact block11639.2.2
    · exact block11640.2.2
    · exact block11641.2.2


theorem block11577 : Check 22 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
    7114688085156437602998 9139658530039360844032 12026456309859855480168 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 21 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([2739844753096196217494, 379946907511422051633, 48046694439566367691, 5407596666055215319, 569019506594078603] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11578.1
    · exact block11633.1
    · exact block11642.1
    · exact block11643.1
    · exact block11644.1
  · refine merge cos48 48 (charge 2240 4 2) 21 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([3310776348679172072656, 488828173037494612977, 67516793413348454607, 8741362275391377123, 1133135145459055566] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11578.2.1
    · exact block11633.2.1
    · exact block11642.2.1
    · exact block11643.2.1
    · exact block11644.2.1
  · refine merge cos48 48 (charge 2240 4 3) 21 4 (many cos48 48 23 2 (many cos48 48 24 1 start))
      (fun i => ([4061925935660292049760, 641407224423396273085, 97266336505375519602, 14461763300111357616, 2256504817488583223] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11578.2.2
    · exact block11633.2.2
    · exact block11642.2.2
    · exact block11643.2.2
    · exact block11644.2.2


theorem block11647 : Check 20 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
    195530957030391761201 238965215074043292937 295927727994444506781 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 19 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([81137191620575700835, 14488349180620171207, 2110789387956177593, 266774708827612751] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11648.1
    · exact block11649.1
    · exact block11650.1
    · exact block11651.1
  · refine merge cos48 48 (charge 2240 4 2) 19 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([94112129112118708103, 17818810054466104815, 2875268488991537810, 429625470903687778] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11648.2.1
    · exact block11649.2.1
    · exact block11650.2.1
    · exact block11651.2.1
  · refine merge cos48 48 (charge 2240 4 3) 19 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([109977070994994443867, 22146949305455421211, 3961155199946716968, 691887345919616504] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11648.2.2
    · exact block11649.2.2
    · exact block11650.2.2
    · exact block11651.2.2


theorem block11646 : Check 21 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
    418013181986444695129 541977407852510120793 717712577547440802675 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 20 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([195530957030391761201, 29093767227588128198, 3707465008782548805, 428755185641697385] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11647.1
    · exact block11652.1
    · exact block11653.1
    · exact block11654.1
  · refine merge cos48 48 (charge 2240 4 2) 20 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([238965215074043292937, 38362771587891555092, 5548411011707616490, 781828888828262428] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11647.2.1
    · exact block11652.2.1
    · exact block11653.2.1
    · exact block11654.2.1
  · refine merge cos48 48 (charge 2240 4 3) 20 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([295927727994444506781, 51491212760410896741, 8452695290937279976, 1425653687410444467] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11647.2.2
    · exact block11652.2.2
    · exact block11653.2.2
    · exact block11654.2.2


theorem block11645 : Check 22 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
    806224421925913058037 1112567906733290520221 1582728683067345531369 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 21 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([418013181986444695129, 52222730943694326944, 5831040265721030751, 612796386081254029] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11646.1
    · exact block11655.1
    · exact block11656.1
    · exact block11657.1
  · refine merge cos48 48 (charge 2240 4 2) 21 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([541977407852510120793, 74245222057085957192, 9592484458529387841, 1251169129489000273] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11646.2.1
    · exact block11655.2.1
    · exact block11656.2.1
    · exact block11657.2.1
  · refine merge cos48 48 (charge 2240 4 3) 21 3 (many cos48 48 23 3 (many cos48 48 24 1 start))
      (fun i => ([717712577547440802675, 108411134279416902999, 16176069348837831621, 2554558457168666406] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11646.2.2
    · exact block11655.2.2
    · exact block11656.2.2
    · exact block11657.2.2


theorem block9428 : Check 23 6 (many cos48 48 24 1 start)
    2854929113376293227909011 3297071480954693264209062 3908445737453497823224979 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 22 6 (many cos48 48 24 1 start)
      (fun i => ([1480248825232918621906519, 66408344104481320348495, 7114688085156437602998, 806224421925913058037, 84498868542773987460, 8198493414139649110, 767610723216355238] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9429.1
    · exact block11201.1
    · exact block11577.1
    · exact block11645.1
    · exact block11658.1
    · exact block11659.1
    · exact block11660.1
  · refine merge cos48 48 (charge 2240 4 2) 22 6 (many cos48 48 24 1 start)
      (fun i => ([1587426669507668093290482, 79109261009108322898955, 9139658530039360844032, 1112567906733290520221, 129271440277672257847, 14632196398525017412, 1699610669984641054] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9429.2.1
    · exact block11201.2.1
    · exact block11577.2.1
    · exact block11645.2.1
    · exact block11658.2.1
    · exact block11659.2.1
    · exact block11660.2.1
  · refine merge cos48 48 (charge 2240 4 3) 22 6 (many cos48 48 24 1 start)
      (fun i => ([1723895326518246986150471, 96261443162099984279729, 12026456309859855480168, 1582728683067345531369, 204919544587527254364, 26914527570447858984, 3763204892998154943] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block9429.2.2
    · exact block11201.2.2
    · exact block11577.2.2
    · exact block11645.2.2
    · exact block11658.2.2
    · exact block11659.2.2
    · exact block11660.2.2


theorem block11675 : Check 9 5 (many cos48 48 24 2 start)
    330165222669317474014 331345391621012870777 332662495858856578375 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 8 5 (many cos48 48 24 2 start)
      (fun i => ([223172463738308278854, 8852422987052038792, 442221902586134541, 9388735705049726, 308081236525152, 122112553669855] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11676.1
    · exact block11677.1
    · exact block11678.1
    · exact block11679.1
    · exact block11680.1
    · exact block11681.1
  · refine merge cos48 48 (charge 2240 4 2) 8 5 (many cos48 48 24 2 start)
      (fun i => ([225437778679658649559, 8760850028213998741, 438095139406188338, 9331837117583202, 310151114248406, 123375763130364] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11676.2.1
    · exact block11677.2.1
    · exact block11678.2.1
    · exact block11679.2.1
    · exact block11680.2.1
    · exact block11681.2.1
  · refine merge cos48 48 (charge 2240 4 3) 8 5 (many cos48 48 24 2 start)
      (fun i => ([227828187905381713911, 8670300549304186264, 434007680811691980, 9275343526984728, 312236006570528, 124652040028192] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11676.2.2
    · exact block11677.2.2
    · exact block11678.2.2
    · exact block11679.2.2
    · exact block11680.2.2
    · exact block11681.2.2


theorem block11674 : Check 10 5 (many cos48 48 24 2 start)
    441822804444529136628 442063313647379203263 442450100623438941391 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 9 5 (many cos48 48 24 2 start)
      (fun i => ([330165222669317474014, 10051416449139731919, 247222688644325170, 12769666628054215, 2779400604095852, 330761233416602] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11675.1
    · exact block11682.1
    · exact block11683.1
    · exact block11684.1
    · exact block11685.1
    · exact block11686.1
  · refine merge cos48 48 (charge 2240 4 2) 9 5 (many cos48 48 24 2 start)
      (fun i => ([331345391621012870777, 9960967515274484427, 246032647434004647, 12887742099701624, 2814455602170462, 336411253485483] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11675.2.1
    · exact block11682.2.1
    · exact block11683.2.1
    · exact block11684.2.1
    · exact block11685.2.1
    · exact block11686.2.1
  · refine merge cos48 48 (charge 2240 4 3) 9 5 (many cos48 48 24 2 start)
      (fun i => ([332662495858856578375, 9871388800762497976, 244855012046211819, 13007111874348912, 2849978449929594, 342157786457188] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11675.2.2
    · exact block11682.2.2
    · exact block11683.2.2
    · exact block11684.2.2
    · exact block11685.2.2
    · exact block11686.2.2


theorem block11673 : Check 11 5 (many cos48 48 24 2 start)
    553819287484807810398 553706519124876597829 553748600784305086969 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 10 5 (many cos48 48 24 2 start)
      (fun i => ([441822804444529136628, 9353052315352084161, 351358882862199858, 50115267249804933, 4926717569724112, 257680834609820] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11674.1
    · exact block11687.1
    · exact block11688.1
    · exact block11689.1
    · exact block11690.1
    · exact block11691.1
  · refine merge cos48 48 (charge 2240 4 2) 10 5 (many cos48 48 24 2 start)
      (fun i => ([442063313647379203263, 9300685874130473223, 354228369218423024, 50736444234396244, 4999080532065890, 261562066836583] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11674.2.1
    · exact block11687.2.1
    · exact block11688.2.1
    · exact block11689.2.1
    · exact block11690.2.1
    · exact block11691.2.1
  · refine merge cos48 48 (charge 2240 4 3) 10 5 (many cos48 48 24 2 start)
      (fun i => ([442450100623438941391, 9248947115447259037, 357136497294855199, 51365892553906233, 5072520675050292, 265501758838289] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11674.2.2
    · exact block11687.2.2
    · exact block11688.2.2
    · exact block11689.2.2
    · exact block11690.2.2
    · exact block11691.2.2


theorem block11672 : Check 12 5 (many cos48 48 24 2 start)
    710981366504962237100 711627706532160058507 712444896451187242449 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 5 (many cos48 48 24 2 start)
      (fun i => ([553819287484807810398, 11650286627160649511, 862666760872686853, 73883629503616023, 3017245686169541, 14759326800386] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11673.1
    · exact block11692.1
    · exact block11693.1
    · exact block11694.1
    · exact block11695.1
    · exact block11696.1
  · refine merge cos48 48 (charge 2240 4 2) 11 5 (many cos48 48 24 2 start)
      (fun i => ([553706519124876597829, 11680140203527164083, 872364421425096105, 74758751947589332, 3050429598256214, 14812229385374] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11673.2.1
    · exact block11692.2.1
    · exact block11693.2.1
    · exact block11694.2.1
    · exact block11695.2.1
    · exact block11696.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 5 (many cos48 48 24 2 start)
      (fun i => ([553748600784305086969, 11711029723070092688, 882180999019475265, 75644552576146059, 3083982237744980, 14865321591715] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11673.2.2
    · exact block11692.2.2
    · exact block11693.2.2
    · exact block11694.2.2
    · exact block11695.2.2
    · exact block11696.2.2


theorem block11697 : Check 12 4 (many cos48 48 13 1 (many cos48 48 24 2 start))
    19054755955042748470 19201760283260384213 19350768985111591670 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 13 1 (many cos48 48 24 2 start))
      (fun i => ([10387952476348720262, 878404654332747991, 65523285540685473, 2093908536991243, 144866992072] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11698.1
    · exact block11699.1
    · exact block11700.1
    · exact block11701.1
    · exact block11702.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 13 1 (many cos48 48 24 2 start))
      (fun i => ([10441600275395554741, 887845137908901459, 66240007377353749, 2113637776358839, 144918352811] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11698.2.1
    · exact block11699.2.1
    · exact block11700.2.1
    · exact block11701.2.1
    · exact block11702.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 13 1 (many cos48 48 24 2 start))
      (fun i => ([10496184932694237694, 897394230876581850, 66964754349093079, 2133555672211160, 144969731760] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11698.2.2
    · exact block11699.2.2
    · exact block11700.2.2
    · exact block11701.2.2
    · exact block11702.2.2


theorem block11671 : Check 13 5 (many cos48 48 24 2 start)
    953816279185793338664 956450395929879249989 959280805530637190157 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 5 (many cos48 48 24 2 start)
      (fun i => ([710981366504962237100, 19054755955042748470, 1212279178116280358, 46728955297616113, 636809431325592, 216400857408317] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11672.1
    · exact block11697.1
    · exact block11703.1
    · exact block11704.1
    · exact block11705.1
    · exact block11706.1
  · refine merge cos48 48 (charge 2240 4 2) 12 5 (many cos48 48 24 2 start)
      (fun i => ([711627706532160058507, 19201760283260384213, 1224426267204005731, 47130283600343444, 634782304059191, 213456393840916] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11672.2.1
    · exact block11697.2.1
    · exact block11703.2.1
    · exact block11704.2.1
    · exact block11705.2.1
    · exact block11706.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 5 (many cos48 48 24 2 start)
      (fun i => ([712444896451187242449, 19350768985111591670, 1236701069466204752, 47535196684321386, 632788139075956, 210551994189174] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11672.2.2
    · exact block11697.2.2
    · exact block11703.2.2
    · exact block11704.2.2
    · exact block11705.2.2
    · exact block11706.2.2


theorem block11708 : Check 12 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
    17200909637449158399 17339014478116089277 17478718959488551376 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
      (fun i => ([9340746307195255767, 819571786471237529, 52657280749687422, 1238827825508962, 10738129701093] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11709.1
    · exact block11710.1
    · exact block11711.1
    · exact block11712.1
    · exact block11713.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
      (fun i => ([9401419161404191717, 827678302138415909, 53168910747581710, 1248242346475951, 10705410961176] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11709.2.1
    · exact block11710.2.1
    · exact block11711.2.1
    · exact block11712.2.1
    · exact block11713.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
      (fun i => ([9462887448099831488, 835869844872739336, 53685610087338232, 1257729551251879, 10672791914219] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11709.2.2
    · exact block11710.2.2
    · exact block11711.2.2
    · exact block11712.2.2
    · exact block11713.2.2


theorem block11707 : Check 13 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
    26287524645473677959 26504986060645309709 26724796471354700688 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
      (fun i => ([17200909637449158399, 1033895906601249998, 32576388801895867, 879474507397418, 341952483268837] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11708.1
    · exact block11714.1
    · exact block11715.1
    · exact block11716.1
    · exact block11717.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
      (fun i => ([17339014478116089277, 1043189029067877722, 32801199849484688, 870397821228992, 336113957452400] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11708.2.1
    · exact block11714.2.1
    · exact block11715.2.1
    · exact block11716.2.1
    · exact block11717.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 14 1 (many cos48 48 24 2 start))
      (fun i => ([17478718959488551376, 1052569701626659099, 33027838925969559, 861430085113772, 330375119122900] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11708.2.2
    · exact block11714.2.2
    · exact block11715.2.2
    · exact block11716.2.2
    · exact block11717.2.2


theorem block11670 : Check 14 5 (many cos48 48 24 2 start)
    1259525180805445773110 1264577009427941227743 1269851981579068374853 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 5 (many cos48 48 24 2 start)
      (fun i => ([953816279185793338664, 26287524645473677959, 996634683271953755, 30517596581512908, 6175207709208239, 1026359086869153] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11671.1
    · exact block11707.1
    · exact block11718.1
    · exact block11719.1
    · exact block11720.1
    · exact block11721.1
  · refine merge cos48 48 (charge 2240 4 2) 13 5 (many cos48 48 24 2 start)
      (fun i => ([956450395929879249989, 26504986060645309709, 1003486978616290323, 30263814422165880, 6053631550736362, 996189660159012] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11671.2.1
    · exact block11707.2.1
    · exact block11718.2.1
    · exact block11719.2.1
    · exact block11720.2.1
    · exact block11721.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 5 (many cos48 48 24 2 start)
      (fun i => ([959280805530637190157, 26724796471354700688, 1010406256762673061, 30015537243690504, 5934713240213627, 966907052028903] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11671.2.2
    · exact block11707.2.2
    · exact block11718.2.2
    · exact block11719.2.2
    · exact block11720.2.2
    · exact block11721.2.2


theorem block11724 : Check 12 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
    14748180990286727223 14860753827603839687 14974457788496779753 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 11 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([8204977580193836151, 700269942042702163, 38343392109823197, 626693072796505, 46767799126805] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11725.1
    · exact block11726.1
    · exact block11727.1
    · exact block11728.1
    · exact block11729.1
  · refine merge cos48 48 (charge 2240 4 2) 11 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([8260435510403167023, 706441344080490914, 38661810579124283, 630018012306827, 46470891496506] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11725.2.1
    · exact block11726.2.1
    · exact block11727.2.1
    · exact block11728.2.1
    · exact block11729.2.1
  · refine merge cos48 48 (charge 2240 4 3) 11 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([8316500568980246625, 712670084301147905, 38982921966857690, 633362625062101, 46175868798631] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11725.2.2
    · exact block11726.2.2
    · exact block11727.2.2
    · exact block11728.2.2
    · exact block11729.2.2


theorem block11723 : Check 13 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
    21765170491810622439 21929118033724003615 22094644205473888721 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 12 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([14748180990286727223, 805746052302262966, 21409795579362382, 1548267361363687, 477589602341021] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11724.1
    · exact block11730.1
    · exact block11731.1
    · exact block11732.1
    · exact block11733.1
  · refine merge cos48 48 (charge 2240 4 2) 12 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([14860753827603839687, 812007865535365931, 21496647009622668, 1527945916773487, 467967766846304] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11724.2.1
    · exact block11730.2.1
    · exact block11731.2.1
    · exact block11732.2.1
    · exact block11733.2.1
  · refine merge cos48 48 (charge 2240 4 3) 12 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([14974457788496779753, 818321195684820669, 21584455690227660, 1507914952057226, 458539779203034] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11724.2.2
    · exact block11730.2.2
    · exact block11731.2.2
    · exact block11732.2.2
    · exact block11733.2.2


theorem block11722 : Check 14 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
    28991129994373673455 29163088018328112279 29337399750949011953 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 13 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([21765170491810622439, 755090985662904678, 37354160463699343, 8433959950032656, 1177815483124023] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11723.1
    · exact block11734.1
    · exact block11735.1
    · exact block11736.1
    · exact block11737.1
  · refine merge cos48 48 (charge 2240 4 2) 13 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([21929118033724003615, 758438963579070002, 36835814560914171, 8254576797624838, 1140766811600858] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11723.2.1
    · exact block11734.2.1
    · exact block11735.2.1
    · exact block11736.2.1
    · exact block11737.2.1
  · refine merge cos48 48 (charge 2240 4 3) 13 4 (many cos48 48 15 1 (many cos48 48 24 2 start))
      (fun i => ([22094644205473888721, 761834424559355820, 36327535883751992, 8079410982788600, 1104883521312104] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11723.2.2
    · exact block11734.2.2
    · exact block11735.2.2
    · exact block11736.2.2
    · exact block11737.2.2


theorem block11669 : Check 15 5 (many cos48 48 24 2 start)
    1603348730410349548884 1609520161249705377021 1615954666272605139303 := by
  refine ⟨?_, ?_, ?_⟩
  · refine merge cos48 48 (charge 2240 4 1) 14 5 (many cos48 48 24 2 start)
      (fun i => ([1259525180805445773110, 28991129994373673455, 1041220003049583051, 133712995646575310, 18985236194590069, 1487218496577777] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11670.1
    · exact block11722.1
    · exact block11738.1
    · exact block11739.1
    · exact block11740.1
    · exact block11741.1
  · refine merge cos48 48 (charge 2240 4 2) 14 5 (many cos48 48 24 2 start)
      (fun i => ([1264577009427941227743, 29163088018328112279, 1032984235546306027, 130865172767929588, 18472203116386972, 1434754558920644] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11670.2.1
    · exact block11722.2.1
    · exact block11738.2.1
    · exact block11739.2.1
    · exact block11740.2.1
    · exact block11741.2.1
  · refine merge cos48 48 (charge 2240 4 3) 14 5 (many cos48 48 24 2 start)
      (fun i => ([1269851981579068374853, 29337399750949011953, 1024988310465843885, 128086792840306083, 17973985180161624, 1384141367983530] : List ℕ).getD i 0) _ (by decide) (by decide +kernel) ?_
    intro i hi
    interval_cases i
    · exact block11670.2.2
    · exact block11722.2.2
    · exact block11738.2.2
    · exact block11739.2.2
    · exact block11740.2.2
    · exact block11741.2.2

end C710.BallCount.Grid.Fast.Ball7
