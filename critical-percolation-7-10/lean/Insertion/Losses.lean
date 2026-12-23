module

public import Insertion.CosInterval

@[expose] public section


/-! A11, lines 867–875 and 886–887. Rational lower bounds for the
six curvature and outer-gap cosine losses. -/
namespace C710.BallCount.Grid.CosInterval

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem inner9 : (19899924963:ℝ)/10^10 ≤ 1 - Real.cos (3) := by
  have h := enclose (x := 3) (l := 0) (u := 2-19899924963/10^10) 1999999999934516381472350
    10007503397246711659328 10007503397246711659328
    (by norm_num) (by decide) (by norm_num [scale, abs_le])
    (by decide +kernel) (by norm_num [scale]) (by norm_num [scale])
  linarith [h.2]

theorem outer9 : (1224174378:ℝ)/10^10 ≤ 1 - Real.cos ((3) / (2*3)) := by
  have h := enclose (x := (3) / (2*3)) (l := 0) (u := 2-1224174378/10^10) 1999999999998181010596455
    1877582561890378869255329 1877582561890378869255329
    (by norm_num) (by decide) (by norm_num [scale, abs_le])
    (by decide +kernel) (by norm_num [scale]) (by norm_num [scale])
  linarith [h.2]

theorem inner8 : (18300535349:ℝ)/10^10 ≤ 1 - Real.cos (51/20) := by
  have h := enclose (x := 51/20) (l := 0) (u := 2-18300535349/10^10) 1999999999952688085613773
    169946464759178256870589 169946464759178256870589
    (by norm_num) (by decide) (by norm_num [scale, abs_le])
    (by decide +kernel) (by norm_num [scale]) (by norm_num [scale])
  linarith [h.2]

theorem outer8 : (889612667:ℝ)/10^10 ≤ 1 - Real.cos ((51/20) / (2*3)) := by
  have h := enclose (x := (51/20) / (2*3)) (l := 0) (u := 2-889612667/10^10) 1999999999998685780155939
    1911038732954064188250447 1911038732954064188250447
    (by norm_num) (by decide) (by norm_num [scale, abs_le])
    (by decide +kernel) (by norm_num [scale]) (by norm_num [scale])
  linarith [h.2]

theorem inner7 : (16736996353:ℝ)/10^10 ≤ 1 - Real.cos (231/100) := by
  have h := enclose (x := 231/100) (l := 0) (u := 2-16736996353/10^10) 1999999999961174762574956
    326300364399914265936311 326300364399914265936311
    (by norm_num) (by decide) (by norm_num [scale, abs_le])
    (by decide +kernel) (by norm_num [scale]) (by norm_num [scale])
  linarith [h.2]

theorem outer7 : (413994326:ℝ)/10^10 ≤ 1 - Real.cos ((231/100) / (2*4)) := by
  have h := enclose (x := (231/100) / (2*4)) (l := 0) (u := 2-413994326/10^10) 1999999999999393355665234
    1958600567073065279637123 1958600567073065279637123
    (by norm_num) (by decide) (by norm_num [scale, abs_le])
    (by decide +kernel) (by norm_num [scale]) (by norm_num [scale])
  linarith [h.2]

end C710.BallCount.Grid.CosInterval
