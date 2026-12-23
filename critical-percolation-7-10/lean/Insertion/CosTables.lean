module

public import Insertion.CosInterval
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-! A11, lines 886–896 of revision 9df3e54. Each stored natural is
2^25 times one plus the rounded cosine. The enclosing endpoints are
checked by the kernel using the same fixed-point proof for all periods. -/

namespace C710.BallCount.Grid
open CosInterval

def unit : ℕ := 2^25

noncomputable def decode (u : ℕ) : ℝ := (u:ℝ)/unit-1

/-- The positive half of a periodic cosine table, including both ends. -/
structure Valid (P : ℕ) (w : ℕ → ℕ) : Prop where
  zero : w 0 = unit*2
  bound : ∀ i ≤ P/2, w i ≤ 2*unit
  error : ∀ i ≤ P/2, |decode (w i) - Real.cos (2*Real.pi*i/P)| ≤ 1/2^25

theorem checked (P i w y a : ℕ) (hp : 0 < P) (hi : 2*i ≤ P)
    (hy : y ≤ 2*scale)
    (h0 : |((2:ℝ)-(2*((314159265358979323846:ℝ)/10^20)*i/P/2^18)^2/2)*scale - y| ≤ (1:ℝ))
    (h1 : iterate 18 y = a)
    (hl : (decode w+1-1/2^25+1/10^20)*scale + 300000000000000 ≤ a)
    (hu : (a:ℝ) + 300000000000000 ≤ (decode w+1+1/2^25-1/10^20)*scale) :
    |decode w - Real.cos (2*Real.pi*i/P)| ≤ 1/2^25 := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have hi' : 2*(i:ℝ) ≤ P := by exact_mod_cast hi
  let t : ℝ := 314159265358979323846/10^20
  have ht : |2*t*i/P| ≤ 4 := by
    rw [abs_of_nonneg (by unfold t; positivity),div_le_iff₀ hp']
    unfold t
    linarith
  have he : |2*t*i/P - 2*Real.pi*i/P| ≤ 1/10^20 := by
    rw [← sub_div,abs_div,abs_of_pos hp',div_le_iff₀ hp',abs_le]
    have h₁ := mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (Nat.cast_nonneg (α := ℝ) i)
    have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) i)
    unfold t
    constructor <;> linarith
  have h := enclose y a a ht hy h0 ⟨h1.ge,h1.le⟩ hl hu
  have g := (Real.abs_cos_sub_cos_le _ _).trans he
  rw [abs_le] at g ⊢
  constructor <;> linarith

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def cos18 : ℕ → ℕ
  | 0 => 67108864
  | 1 => 65085284
  | 2 => 59258618
  | 3 => 50331648
  | 4 => 39381098
  | 5 => 27727766
  | 6 => 16777216
  | 7 => 7850246
  | 8 => 2023580
  | 9 => 0
  | _ => 0

theorem valid18 : Valid 18 cos18 := by
  refine ⟨by rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> decide
  intro i hi
  interval_cases i
  · exact checked 18 0 67108864 2000000000000000000000000 2000000000000000000000000
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 1 65085284 1999999999999113446626036 1939692620785888916630036
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 2 59258618 1999999999996453786504144 1766044443118841589843065
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 3 50331648 1999999999992021019634324 1499999999999393579600782
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 4 39381098 1999999999985815146016576 1173648177665300531643766
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 5 27727766 1999999999977836165650900 826351822329893099323664
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 6 16777216 1999999999968084078537296 499999999995178418430869
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 7 7850246 1999999999956558884675764 233955556875338577400546
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 8 2023580 1999999999943260584066304 60307379209576102552739
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 18 9 0 1999999999928189176708916 176
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])

def cos30 : ℕ → ℕ
  | 0 => 67108864
  | 1 => 66375619
  | 2 => 64207931
  | 3 => 60700538
  | 4 => 56006729
  | 5 => 50331648
  | 6 => 43923322
  | 7 => 37061825
  | 8 => 30047039
  | 9 => 23185542
  | 10 => 16777216
  | 11 => 11102135
  | 12 => 6408326
  | 13 => 2900933
  | 14 => 733245
  | 15 => 0
  | _ => 0

theorem valid30 : Valid 30 cos30 := by
  refine ⟨by rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> decide
  intro i hi
  interval_cases i
  · exact checked 30 0 67108864 2000000000000000000000000 2000000000000000000000000
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 1 66375619 1999999999999680840785373 1978147600733802421288607
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 2 64207931 1999999999998723363141492 1913545457642588310107491
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 3 60700538 1999999999997127567068357 1809016994374874439220569
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 4 56006729 1999999999994893452565968 1669130606358629349031936
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 5 50331648 1999999999992021019634324 1499999999999393579600782
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 6 43923322 1999999999988510268273427 1309016994373827091461081
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 7 37061825 1999999999984361198483275 1104528463265751747905323
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 8 30047039 1999999999979573810263870 895471536729531350123908
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 9 23185542 1999999999974148103615210 690983005621197127916908
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 10 16777216 1999999999968084078537296 499999999995178418430869
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 11 11102135 1999999999961381735030128 330869393635627312860180
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 12 6408326 1999999999954041073093707 190983005619408798845314
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 13 2900933 1999999999946062092728030 86454542352419805490607
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 14 733245 1999999999937444793933100 21852399263016461295780
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 30 15 0 1999999999928189176708916 176
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])

def cos48 : ℕ → ℕ
  | 0 => 67108864
  | 1 => 66821801
  | 2 => 65965524
  | 3 => 64554685
  | 4 => 62613423
  | 5 => 60174953
  | 6 => 57280998
  | 7 => 53981076
  | 8 => 50331648
  | 9 => 46395157
  | 10 => 42238958
  | 11 => 37934164
  | 12 => 33554432
  | 13 => 29174700
  | 14 => 24869906
  | 15 => 20713707
  | 16 => 16777216
  | 17 => 13127788
  | 18 => 9827866
  | 19 => 6933911
  | 20 => 4495441
  | 21 => 2554179
  | 22 => 1143340
  | 23 => 287063
  | 24 => 0
  | _ => 0

theorem valid48 : Valid 48 cos48 := by
  refine ⟨by rfl, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> decide
  intro i hi
  interval_cases i
  · exact checked 48 0 67108864 2000000000000000000000000 2000000000000000000000000
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 1 66821801 1999999999999875328431787 1991444861373853590876567
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 2 65965524 1999999999999501313727146 1965925826289103653674124
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 3 64554685 1999999999998877955886077 1923879532511274951288507
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 4 62613423 1999999999998005254908581 1866025403784378427248868
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 5 60174953 1999999999996883210794658 1793353340291133554054654
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 6 57280998 1999999999995511823544308 1707106781186380161038355
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 7 53981076 1999999999993891093157530 1608761429008382873621837
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 8 50331648 1999999999992021019634324 1499999999999393579600782
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 9 46395157 1999999999989901602974692 1382683432364199201482622
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 10 42238958 1999999999987532843178632 1258819045101234839755224
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 11 37934164 1999999999984914740246144 1130526192218267290825890
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 12 33554432 1999999999982047294177229 999999999997645452498187
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 13 29174700 1999999999978930504971887 869473807776987486640902
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 14 24869906 1999999999975564372630118 741180954893903988201989
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 15 20713707 1999999999971948897151921 617316567630689012218778
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 16 16777216 1999999999968084078537296 499999999995178418430869
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 17 13127788 1999999999963969916786245 391238570985997204076376
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 18 9827866 1999999999959606411898766 292893218807861516834863
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 19 6933911 1999999999954993563874859 206646659703091970915260
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 20 4495441 1999999999950131372714525 133974596210122114054636
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 21 2554179 1999999999945019838417764 76120467483896237754539
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 22 1143340 1999999999939658960984575 34074173707183818216744
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 23 287063 1999999999934048740414959 8555138624029756652021
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])
  · exact checked 48 24 0 1999999999928189176708916 176
      (by decide) (by decide) (by decide) (by norm_num [scale, abs_le]) (by decide +kernel)
      (by norm_num [decode, unit, scale]) (by norm_num [decode, unit, scale])

end C710.BallCount.Grid
