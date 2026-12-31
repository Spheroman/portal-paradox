import PortalCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt

/-!
# The portal paradox, with mass and inertia

What if the orange portal brakes, or stops dead while the cube is only part of the way through?
Then the part of the cube that is out is moving, and the part still on the platform is not.
This file puts a mass on each part, applies Newton's second law to each, and lets them pull
or push on each other through the portal.

* `seated_iff`      : how hard the piston can brake before the cube is pulled off the platform.
* `shared_speed`    : if the portal stops dead, the two parts share the momentum.
* `flies_out`       : if the piston was fast enough, the rest of the cube is dragged through (B).
* `falls_back`      : if it was too slow, the cube drops back and is left part of the way through.
* `SuddenStop.drifts` : gravity on the far side also moves the cube sideways while it is in the air.
* `portal_supplies_energy` : the cube's kinetic energy comes from the portal, not from any force.
* `sudden_stop_exists` : the motion described really exists, and ends in finite time.

Assumptions: the cube is rigid and uniform, the pull between the two parts passes unchanged
through the portal, the platform can push but not pull (except in `seated_with_grip_iff` and
`held_through_stop`), and there is no friction or air. The cube is also taken to stay upright.
In fact gravity pulls the part that is out off-centre, so the cube tilts while it is in the air.
`animations/simulate.py` includes that; it matters little at high speed and a lot near the threshold.
-/

open Set

namespace PortalDynamics

/-- The cube, gravity, and the direction the blue portal faces. -/
structure Setup where
  /-- mass of the cube -/
  m : ℝ
  /-- height of the cube -/
  h : ℝ
  /-- strength of gravity -/
  g : ℝ
  /-- cosine of the angle between the blue portal's normal and straight up -/
  c : ℝ
  m_pos : 0 < m
  h_pos : 0 < h
  g_pos : 0 < g
  /-- the blue portal faces at least slightly upwards -/
  c_pos : 0 < c
  c_le_one : c ≤ 1

namespace Setup
variable (S : Setup)

/-- Mass of the part that is out, when a length `q` of the cube is out. -/
noncomputable def massOut (q : ℝ) : ℝ := S.m * (q / S.h)

/-- Mass of the part that is still on the orange side. -/
noncomputable def massIn (q : ℝ) : ℝ := S.m * ((S.h - q) / S.h)

/-- The two parts make up the whole cube. -/
theorem mass_total (q : ℝ) : S.massOut q + S.massIn q = S.m := by
  have := S.h_pos.ne'
  unfold massOut massIn; field_simp; ring

/-- **Newton's second law for each part**, at an instant when a length `q` is out.
`aOut` is the acceleration of the part that is out, along the blue portal's normal.
`aIn` is the upward acceleration of the part still on the orange side.
`pull` is the force with which the parts pull on each other through the portal (negative if
they push), and `N` is the push of the platform. -/
structure Newton (q aOut aIn pull N : ℝ) : Prop where
  out_part : S.massOut q * aOut = -pull - S.massOut q * S.g * S.c
  in_part : S.massIn q * aIn = pull + N - S.massIn q * S.g

/-! ## Braking gradually -/

/-- **The braking limit.** While the cube sits on the platform, the part that is out slows down
with the piston, at rate `D`. This is possible, with a platform that can only push, exactly when
gravity is enough to provide that braking. -/
theorem seated_iff (q D : ℝ) :
    (∃ pull N, 0 ≤ N ∧ S.Newton q (-D) 0 pull N) ↔ D * q ≤ S.g * ((S.h - q) + S.c * q) := by
  have hh := S.h_pos
  have hk : 0 < S.m / S.h := div_pos S.m_pos hh
  have e1 : S.massOut q = S.m / S.h * q := by unfold massOut; ring
  have e2 : S.massIn q = S.m / S.h * (S.h - q) := by unfold massIn; ring
  have key : S.massIn q * S.g + S.massOut q * S.g * S.c - S.massOut q * D
      = S.m / S.h * (S.g * ((S.h - q) + S.c * q) - D * q) := by rw [e1, e2]; ring
  constructor
  · rintro ⟨pull, N, hN, h1, h2⟩
    have : 0 ≤ S.m / S.h * (S.g * ((S.h - q) + S.c * q) - D * q) := by
      rw [← key]; linarith
    linarith [nonneg_of_mul_nonneg_right this hk]
  · intro h
    refine ⟨S.massOut q * D - S.massOut q * S.g * S.c,
      S.massIn q * S.g + S.massOut q * S.g * S.c - S.massOut q * D, ?_, ?_, ?_⟩
    · rw [key]; exact mul_nonneg hk.le (by linarith)
    · ring
    · ring

/-- The cube can stay seated for the whole crossing exactly when the braking never needs more
than the part of gravity that points back into the blue portal. -/
theorem seated_throughout_iff (D : ℝ) :
    (∀ q ∈ Icc 0 S.h, ∃ pull N, 0 ≤ N ∧ S.Newton q (-D) 0 pull N) ↔ D ≤ S.g * S.c := by
  simp only [S.seated_iff]
  constructor
  · intro H
    have := H S.h ⟨S.h_pos.le, le_rfl⟩
    exact le_of_mul_le_mul_right (by linarith) S.h_pos
  · intro H q hq
    have h1 := mul_le_mul_of_nonneg_right H hq.1
    have h2 := mul_nonneg S.g_pos.le (sub_nonneg.2 hq.2)
    linarith

/-- A piston at steady speed, as in the picture, never pulls the cube off the platform. -/
theorem steady_stays_seated {q : ℝ} (hq : q ∈ Icc 0 S.h) :
    ∃ pull N, 0 ≤ N ∧ S.Newton q (-0) 0 pull N :=
  (S.seated_throughout_iff 0).2 (mul_pos S.g_pos S.c_pos).le q hq

/-! ## A platform that can also pull

A cube that just rests on the platform can only be pushed by it. If the cube is stuck down, the
platform can also pull, up to some grip strength `F`. Here the mass no longer cancels. -/

/-- **The braking limit with grip.** A platform that can pull with a force of up to `F` lets the
piston brake harder before the cube comes loose. `F = 0` is a cube that is just resting. -/
theorem seated_with_grip_iff (q D F : ℝ) :
    (∃ pull N, -F ≤ N ∧ S.Newton q (-D) 0 pull N) ↔
      S.m * (D * q) ≤ S.m * (S.g * ((S.h - q) + S.c * q)) + F * S.h := by
  have hh := S.h_pos
  have key : (S.massIn q * S.g + S.massOut q * S.g * S.c - S.massOut q * D) * S.h
      = S.m * (S.g * ((S.h - q) + S.c * q)) - S.m * (D * q) := by
    have := hh.ne'
    unfold massIn massOut; field_simp
  constructor
  · rintro ⟨pull, N, hN, h1, h2⟩
    have e : N = S.massIn q * S.g + S.massOut q * S.g * S.c - S.massOut q * D := by linarith
    have := mul_le_mul_of_nonneg_right (e ▸ hN) hh.le
    rw [key] at this
    linarith
  · intro h
    refine ⟨S.massOut q * D - S.massOut q * S.g * S.c,
      S.massIn q * S.g + S.massOut q * S.g * S.c - S.massOut q * D, ?_, by ring, by ring⟩
    refine le_of_mul_le_mul_right ?_ hh
    rw [key]; linarith

/-- **Holding on through a dead stop.** If the portal stops dead with a length `q` out, the platform
must pull with an impulse of `massOut q * v` to keep the cube where it is. Since the stop takes no
time, no finite grip is enough; only a cube that is truly fixed to the platform stays put. -/
theorem held_through_stop {q v J P : ℝ} (out_part : S.massOut q * (0 - v) = -J)
    (in_part : S.massIn q * (0 - 0) = J - P) : P = S.massOut q * v := by
  linarith

/-! ## Where the energy comes from -/

/-- Kinetic energy of the part that is out, when it moves at speed `v` and the rest is at rest. -/
noncomputable def kinetic (q v : ℝ) : ℝ := S.massOut q * v ^ 2 / 2

/-- **The portal supplies the energy.** While a steady piston passes over the cube, the forces on
the cube do no work: those on the part that is out cancel, and the rest is not moving. Yet the
cube goes from no kinetic energy to `m v² / 2`. The portal is all that is left to supply it. -/
theorem portal_supplies_energy (v : ℝ) :
    (∀ q pull N, S.Newton q 0 0 pull N →
      (-pull - S.massOut q * S.g * S.c) * v + (pull + N - S.massIn q * S.g) * 0 = 0) ∧
    S.kinetic 0 v = 0 ∧ S.kinetic S.h v = S.m * v ^ 2 / 2 := by
  have hh := S.h_pos.ne'
  refine ⟨fun q pull N n => ?_, by simp [kinetic, massOut], by simp [kinetic, massOut, hh]⟩
  rw [← n.out_part]; ring

/-! ## Stopping dead -/

/-- The portal stops dead with a length `q` out. The part that is out was moving at `v`, the rest
was at rest, and afterwards the rigid cube moves at a single speed `u`. The parts exchange an
impulse `J` through the portal. (The platform gives none: it cannot pull, and the cube is
moving away from it.) -/
structure Yank (q v u J : ℝ) : Prop where
  out_part : S.massOut q * (u - v) = -J
  in_part : S.massIn q * (u - 0) = J

/-- **Sharing the momentum.** If a third of the cube is out, the cube keeps a third of the speed. -/
theorem shared_speed {q v u J : ℝ} (y : S.Yank q v u J) : u = q / S.h * v := by
  have h1 := y.out_part
  have h2 := y.in_part
  have h3 := S.mass_total q
  have h4 : S.m * u = S.m * (q / S.h * v) := by
    have : S.massOut q * v = S.m * (q / S.h * v) := by unfold massOut; ring
    rw [← this, ← h3]; linarith
  exact mul_left_cancel₀ S.m_pos.ne' h4

/-- The yank shares momentum, but it costs energy, like any collision in which things end up moving
together. If a third of the cube is out, a third of the kinetic energy is left. -/
theorem yank_energy {q v u J : ℝ} (y : S.Yank q v u J) :
    S.m * u ^ 2 / 2 = q / S.h * S.kinetic q v := by
  rw [S.shared_speed y]; unfold kinetic massOut; ring

/-- With the portal at rest and the cube off the platform, the mass cancels and the cube slows at
a rate set by how much of it is on each side. -/
theorem accel_eq {q a pull : ℝ} (n : S.Newton q a a pull 0) :
    a = -(S.g * ((S.h - q) + S.c * q) / S.h) := by
  have hh := S.h_pos.ne'
  have h1 := n.out_part
  have h2 := n.in_part
  have h3 := S.mass_total q
  have h4 : S.m * a = S.m * -(S.g * ((S.h - q) + S.c * q) / S.h) := by
    have : S.massIn q * S.g + S.massOut q * S.g * S.c
        = S.m * (S.g * ((S.h - q) + S.c * q) / S.h) := by
      unfold massIn massOut; ring
    rw [mul_neg, ← this]
    nth_rw 1 [← h3]
    linarith
  exact mul_left_cancel₀ S.m_pos.ne' h4

theorem newton_of_accel (q : ℝ) :
    ∃ pull, S.Newton q (-(S.g * ((S.h - q) + S.c * q) / S.h))
      (-(S.g * ((S.h - q) + S.c * q) / S.h)) pull 0 := by
  have hh := S.h_pos.ne'
  refine ⟨S.massOut q * (S.g * ((S.h - q) + S.c * q) / S.h) - S.massOut q * S.g * S.c, ?_, ?_⟩
  · ring
  · unfold massIn massOut; field_simp; ring

/-- Potential energy per unit mass when a length `q` is out (the portal being at rest). -/
noncomputable def U (q : ℝ) : ℝ := S.g * (S.h * q - (1 - S.c) * q ^ 2 / 2) / S.h

theorem U_lt {a b : ℝ} (hab : a < b) (hb : b ≤ S.h) : S.U a < S.U b := by
  have hh := S.h_pos
  have h1 : S.U b - S.U a = S.g * ((b - a) * (S.h - (1 - S.c) * ((a + b) / 2))) / S.h := by
    unfold U; ring
  have h2 : 0 < S.h - (1 - S.c) * ((a + b) / 2) := by
    have h3 : (1 - S.c) * ((a + b) / 2) ≤ (1 - S.c) * S.h :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [S.c_le_one])
    have := mul_pos S.c_pos hh
    linarith
  have : 0 < S.U b - S.U a := by
    rw [h1]; exact div_pos (mul_pos S.g_pos (mul_pos (by linarith) h2)) hh
  linarith

/-- The piston speed needed for the cube to make it out, if the portal stops dead with a length
`q₀` of the cube out. -/
noncomputable def threshold (q₀ : ℝ) : ℝ := √(2 * (S.U S.h - S.U q₀)) * (S.h / q₀)

/-- The threshold written out. The mass of the cube does not appear. -/
theorem threshold_eq {q₀ : ℝ} (_ : 0 < q₀) : S.threshold q₀ =
    √(S.g * ((S.h - q₀) ^ 2 + S.c * (S.h ^ 2 - q₀ ^ 2)) / S.h) * (S.h / q₀) := by
  unfold threshold U; congr 2; ring

/-- The speed at which the cube comes free. -/
noncomputable def exitSpeed (q₀ v : ℝ) : ℝ := √((q₀ / S.h * v) ^ 2 - 2 * (S.U S.h - S.U q₀))

theorem threshold_le_iff {q₀ v : ℝ} (h₀ : 0 < q₀) (hv : 0 ≤ v) :
    S.threshold q₀ ≤ v ↔ 2 * (S.U S.h - S.U q₀) ≤ (q₀ / S.h * v) ^ 2 := by
  have hh := S.h_pos
  have hr : 0 < S.h / q₀ := div_pos hh h₀
  have e : v / (S.h / q₀) = q₀ / S.h * v := by field_simp
  rw [threshold, ← le_div_iff₀ hr, e, Real.sqrt_le_iff]
  exact and_iff_right (by positivity)

/-- The portal stops dead at time 0, with a length `q₀` out and the piston moving at `v`.
`q t` is the length out at time `t`, `w` its rate of change (the speed of the cube) and `a` its
acceleration. We follow the cube until time `τ`, when it is either all the way out or back on the
platform. -/
structure SuddenStop (q₀ v : ℝ) (q w a : ℝ → ℝ) (τ : ℝ) : Prop where
  τ_pos : 0 < τ
  start : q 0 = q₀
  yank : ∃ J, S.Yank q₀ v (w 0) J
  speed : ∀ t ∈ Icc 0 τ, HasDerivWithinAt q (w t) (Icc 0 τ) t
  accel : ∀ t ∈ Icc 0 τ, HasDerivWithinAt w (a t) (Icc 0 τ) t
  newton : ∀ t ∈ Icc 0 τ, ∃ pull, S.Newton (q t) (a t) (a t) pull 0
  between : ∀ t ∈ Ioo 0 τ, q t ∈ Ioo q₀ S.h
  ends : q τ = S.h ∨ q τ = q₀

namespace SuddenStop
variable {S} {q₀ v τ : ℝ} {q w a : ℝ → ℝ}

/-- Conservation of energy after the yank. -/
theorem energy (s : S.SuddenStop q₀ v q w a τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    w t ^ 2 = (q₀ / S.h * v) ^ 2 - 2 * (S.U (q t) - S.U q₀) := by
  have hh := S.h_pos.ne'
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, s.τ_pos.le⟩
  have hd : ∀ x ∈ Icc 0 τ,
      HasDerivWithinAt (fun x => w x ^ 2 + 2 * S.U (q x)) 0 (Icc 0 τ) x := by
    intro x hx
    obtain ⟨pull, n⟩ := s.newton x hx
    have hq := s.speed x hx
    have hU : HasDerivWithinAt (fun x => S.U (q x))
        (S.g * (S.h * w x - (1 - S.c) * (2 * q x * w x) / 2) / S.h) (Icc 0 τ) x := by
      have h2 := ((hq.fun_pow 2).const_mul (1 - S.c)).div_const 2
      have := (((hq.const_mul S.h).fun_sub h2).const_mul S.g).div_const S.h
      exact this.congr_deriv (by norm_num)
    have := ((s.accel x hx).fun_pow 2).fun_add (hU.const_mul 2)
    refine this.congr_deriv ?_
    rw [S.accel_eq n]; field_simp; ring
  have := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hd (by simp) h0 ht
  have e : w t ^ 2 + 2 * S.U (q t) = w 0 ^ 2 + 2 * S.U (q 0) := by
    simpa [sub_eq_zero] using this
  obtain ⟨J, y⟩ := s.yank
  rw [s.start, S.shared_speed y] at e
  linarith

/-- Until it is all out, a cube that started fast enough never comes to rest. -/
theorem w_ne_zero (s : S.SuddenStop q₀ v q w a τ)
    (hv : 2 * (S.U S.h - S.U q₀) ≤ (q₀ / S.h * v) ^ 2) {t : ℝ} (ht : t ∈ Ioo 0 τ) : w t ≠ 0 := by
  intro h
  have e := s.energy (Ioo_subset_Icc_self ht)
  have := S.U_lt (s.between t ht).2 le_rfl
  rw [h] at e
  nlinarith

/-- **B, by inertia.** If the piston was fast enough, the part that is out drags the rest of the
cube off the platform and through the portal, and the cube comes free at `exitSpeed`. -/
theorem flies_out (s : S.SuddenStop q₀ v q w a τ) (h₀ : 0 < q₀) (hv : 0 < v)
    (fast : S.threshold q₀ ≤ v) : q τ = S.h ∧ w τ = S.exitSpeed q₀ v := by
  have hE := (S.threshold_le_iff h₀ hv.le).1 fast
  have hτ : τ ∈ Icc 0 τ := ⟨s.τ_pos.le, le_rfl⟩
  have out : q τ = S.h := by
    refine s.ends.resolve_right fun hback => ?_
    -- going up and coming back would mean stopping in between
    obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_zero (f := q) (f' := w) s.τ_pos
      (fun x hx => (s.speed x hx).continuousWithinAt) (by rw [s.start, hback])
      (fun x hx => (s.speed x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    exact s.w_ne_zero hE ht h
  refine ⟨out, ?_⟩
  have e := s.energy hτ
  rw [out] at e
  have w0 : 0 < w 0 := by
    obtain ⟨J, y⟩ := s.yank
    rw [S.shared_speed y]; exact mul_pos (div_pos h₀ S.h_pos) hv
  have nonneg : 0 ≤ w τ := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc' s.τ_pos.le
      (fun x hx => (s.accel x hx).continuousWithinAt) ⟨hneg.le, w0.le⟩
    refine s.w_ne_zero hE ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩ h
    · rintro rfl; exact w0.ne' h
    · rintro rfl; exact hneg.ne h
  rw [exitSpeed, ← e, Real.sqrt_sq nonneg]

/-- Above the threshold, the cube is still moving when it comes free. -/
theorem exitSpeed_pos (h₀ : 0 < q₀) (hv : 0 < v) (fast : S.threshold q₀ < v) :
    0 < S.exitSpeed q₀ v := by
  have hr : 0 < S.h / q₀ := div_pos S.h_pos h₀
  have e : v / (S.h / q₀) = q₀ / S.h * v := by field_simp
  have h1 : √(2 * (S.U S.h - S.U q₀)) < q₀ / S.h * v := by
    rw [← e, lt_div_iff₀ hr]; exact fast
  have h2 := (Real.sqrt_lt' (mul_pos (div_pos h₀ S.h_pos) hv)).1 h1
  exact Real.sqrt_pos.2 (by linarith)

/-- **Neither A nor B.** If the piston was too slow, the cube hops off the platform but never gets
all the way out. It ends up back on the platform, still part of the way through. -/
theorem falls_back (s : S.SuddenStop q₀ v q w a τ) (h₀ : 0 < q₀) (hv : 0 < v)
    (slow : v < S.threshold q₀) : q τ = q₀ := by
  refine s.ends.resolve_left fun hout => ?_
  have e := s.energy ⟨s.τ_pos.le, le_rfl⟩
  rw [hout] at e
  have := (S.threshold_le_iff h₀ hv.le).not.1 slow.not_ge
  nlinarith [sq_nonneg (w τ)]

end SuddenStop

/-! ## Sideways drift

Gravity on the part that is out does not point straight back into the blue portal. It also pulls
that part down the slope, which on the orange side means sideways. -/

/-- Newton's second law sideways for each part, when the cube is off the platform. `s` is the sine
of the blue portal's tilt, `ax` the sideways acceleration of the (rigid, upright) cube, and `shear`
the sideways force between the parts. -/
structure Sideways (s q ax shear : ℝ) : Prop where
  out_part : S.massOut q * ax = -shear + S.massOut q * S.g * s
  in_part : S.massIn q * ax = shear

/-- Only the part that is out is pulled sideways, but it has to move the whole cube. -/
theorem sideways_accel {s q ax shear : ℝ} (n : S.Sideways s q ax shear) :
    ax = S.g * s * (q / S.h) := by
  have h3 := S.mass_total q
  have h4 : S.m * ax = S.m * (S.g * s * (q / S.h)) := by
    have : S.massOut q * S.g * s = S.m * (S.g * s * (q / S.h)) := by unfold massOut; ring
    rw [← this, ← h3]
    linarith [n.out_part, n.in_part]
  exact mul_left_cancel₀ S.m_pos.ne' h4

/-- **It lands to one side.** Whenever the portal stops dead partway and the blue portal is tilted,
the cube has moved down the slope (to the right, in the picture) by the time it lands or gets
out. Here `x` is the sideways position and `vx` the sideways speed. -/
theorem SuddenStop.drifts {S : Setup} {q₀ v τ s : ℝ} {q w a x vx ax : ℝ → ℝ}
    (m : S.SuddenStop q₀ v q w a τ) (h₀ : 0 < q₀) (hs : 0 < s)
    (x0 : x 0 = 0) (vx0 : vx 0 = 0)
    (dx : ∀ t ∈ Icc 0 τ, HasDerivWithinAt x (vx t) (Icc 0 τ) t)
    (dvx : ∀ t ∈ Icc 0 τ, HasDerivWithinAt vx (ax t) (Icc 0 τ) t)
    (newton : ∀ t ∈ Icc 0 τ, ∃ shear, S.Sideways s (q t) (ax t) shear) : 0 < x τ := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, m.τ_pos.le⟩
  have hτ : τ ∈ Icc 0 τ := ⟨m.τ_pos.le, le_rfl⟩
  have mono : ∀ f f' : ℝ → ℝ, (∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t) →
      (∀ t ∈ Ioo 0 τ, 0 < f' t) → StrictMonoOn f (Icc 0 τ) := fun f f' hf hpos =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (fun t ht => (hf t ht).continuousWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        rw [((hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
        exact hpos t ht
  have speeding : StrictMonoOn vx (Icc 0 τ) := mono vx ax dvx fun t ht => by
    obtain ⟨shear, n⟩ := newton t (Ioo_subset_Icc_self ht)
    rw [S.sideways_accel n]
    exact mul_pos (mul_pos S.g_pos hs) (div_pos (h₀.trans (m.between t ht).1) S.h_pos)
  have moving : StrictMonoOn x (Icc 0 τ) := mono x vx dx fun t ht => by
    simpa [vx0] using speeding h0 (Ioo_subset_Icc_self ht) ht.1
  simpa [x0] using moving h0 hτ m.τ_pos

/-! ## The motion exists -/

/-- The equation of motion after the yank has a solution for every starting speed. -/
theorem solution_exists (q₀ u : ℝ) : ∃ q w : ℝ → ℝ, q 0 = q₀ ∧ w 0 = u ∧
    (∀ t, HasDerivAt q (w t) t) ∧
    ∀ t, HasDerivAt w (-(S.g * ((S.h - q t) + S.c * q t) / S.h)) t := by
  have hh := S.h_pos.ne'
  rcases S.c_le_one.eq_or_lt with hc | hc
  · refine ⟨fun t => q₀ + u * t - S.g * t ^ 2 / 2, fun t => u - S.g * t, by simp, by simp, ?_, ?_⟩
    · intro t
      have h1 := ((hasDerivAt_id' t).const_mul u).const_add q₀
      have h2 := (((hasDerivAt_id' t).fun_pow 2).const_mul S.g).div_const 2
      exact (h1.fun_sub h2).congr_deriv (by norm_num; ring)
    · intro t
      refine (((hasDerivAt_id' t).const_mul S.g).const_sub u).congr_deriv ?_
      rw [hc]; field_simp; ring
  · have hc' : (1 - S.c) ≠ 0 := by linarith
    have hk : 0 < S.g * (1 - S.c) / S.h :=
      div_pos (mul_pos S.g_pos (by linarith)) S.h_pos
    obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, r ≠ 0 ∧ r ^ 2 = S.g * (1 - S.c) / S.h :=
      ⟨√(S.g * (1 - S.c) / S.h), (Real.sqrt_pos.2 hk).ne', Real.sq_sqrt hk.le⟩
    -- the length out at which the forces would balance
    let b := S.h / (1 - S.c)
    have hcosh : ∀ t, HasDerivAt (fun t => Real.cosh (r * t)) (Real.sinh (r * t) * r) t :=
      fun t => by simpa using ((hasDerivAt_id' t).const_mul r).cosh
    have hsinh : ∀ t, HasDerivAt (fun t => Real.sinh (r * t)) (Real.cosh (r * t) * r) t :=
      fun t => by simpa using ((hasDerivAt_id' t).const_mul r).sinh
    refine ⟨fun t => b + (q₀ - b) * Real.cosh (r * t) + u / r * Real.sinh (r * t),
      fun t => (q₀ - b) * r * Real.sinh (r * t) + u * Real.cosh (r * t), by simp, by simp, ?_, ?_⟩
    · intro t
      have h1 := ((hcosh t).const_mul (q₀ - b)).const_add b
      exact (h1.fun_add ((hsinh t).const_mul (u / r))).congr_deriv (by field_simp)
    · intro t
      refine (((hsinh t).const_mul ((q₀ - b) * r)).fun_add
        ((hcosh t).const_mul u)).congr_deriv ?_
      have h3 : ∀ x : ℝ, -(S.g * ((S.h - x) + S.c * x) / S.h) = r ^ 2 * (x - b) := by
        intro x; rw [hr2]; simp only [b]; field_simp; ring
      rw [h3]; field_simp; ring

/-- **The motion really happens**: for every piston speed and every stopping point, there is a
motion satisfying all the assumptions, and it ends in finite time. -/
theorem sudden_stop_exists {q₀ v : ℝ} (h₀ : 0 < q₀) (hq : q₀ < S.h) (hv : 0 < v) :
    ∃ q w a τ, S.SuddenStop q₀ v q w a τ := by
  have hh := S.h_pos
  have hu : 0 < q₀ / S.h * v := mul_pos (div_pos h₀ hh) hv
  have hgc : 0 < S.g * S.c := mul_pos S.g_pos S.c_pos
  obtain ⟨q, w, hq0, hw0, dq, dw⟩ := S.solution_exists q₀ (q₀ / S.h * v)
  have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (dq t).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (dw t).continuousAt
  -- just after the start, the cube is on its way up
  obtain ⟨ε, hε, near⟩ : ∃ ε > 0, ∀ t ∈ Ioc 0 ε, q t ∈ Ioo q₀ S.h := by
    have n1 : ∀ᶠ t in nhds (0 : ℝ), 0 < w t := cw.continuousAt.eventually_const_lt (by rwa [hw0])
    have n2 : ∀ᶠ t in nhds (0 : ℝ), q t < S.h :=
      cq.continuousAt.eventually_lt_const (by rwa [hq0])
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (n1.and n2)
    have H' : ∀ t, 0 ≤ t → t ≤ δ / 2 → 0 < w t ∧ q t < S.h := fun t h1 h2 =>
      H (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]; linarith)
    refine ⟨δ / 2, by linarith, fun t ht => ⟨?_, (H' t ht.1.le ht.2).2⟩⟩
    have mono : StrictMonoOn q (Icc 0 (δ / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) cq.continuousOn fun x hx => by
        rw [interior_Icc] at hx
        rw [(dq x).deriv]; exact (H' x hx.1.le hx.2.le).1
    simpa [hq0] using mono ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2⟩ ht.1
  -- gravity cannot let it hang between the two ends for ever
  let done : Set ℝ := {t | ε ≤ t ∧ (q t ≤ q₀ ∨ S.h ≤ q t)}
  have closed : IsClosed done :=
    isClosed_Ici.inter ((isClosed_le cq continuous_const).union (isClosed_le continuous_const cq))
  have nonempty : done.Nonempty := by
    by_contra hne
    have inside : ∀ t, 0 < t → q t < S.h := by
      intro t ht
      by_cases hle : t ≤ ε
      · exact (near t ⟨ht, hle⟩).2
      · by_contra hbad
        exact hne ⟨t, (not_le.1 hle).le, .inr (not_lt.1 hbad)⟩
    have wle : ∀ t, 0 ≤ t → w t ≤ q₀ / S.h * v - S.g * S.c * t := by
      have anti : AntitoneOn (fun t => w t + S.g * S.c * t) (Ici 0) := by
        have hd : ∀ x, HasDerivAt (fun t => w t + S.g * S.c * t)
            (-(S.g * ((S.h - q x) + S.c * q x) / S.h) + S.g * S.c * 1) x :=
          fun x => (dw x).fun_add ((hasDerivAt_id' x).const_mul _)
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        have h1 : -(S.g * ((S.h - q x) + S.c * q x) / S.h) + S.g * S.c * 1
            = -(S.g * ((1 - S.c) * (S.h - q x)) / S.h) := by field_simp; ring
        rw [h1]
        have h2 : 0 ≤ (1 - S.c) * (S.h - q x) :=
          mul_nonneg (by linarith [S.c_le_one]) (by linarith [inside x hx])
        have := div_nonneg (mul_nonneg S.g_pos.le h2) hh.le
        linarith
      intro t ht
      have := anti self_mem_Ici ht ht
      simp only [hw0, mul_zero, add_zero] at this
      linarith
    have qle : ∀ t, 0 ≤ t → q t ≤ q₀ + q₀ / S.h * v * t - S.g * S.c * t ^ 2 / 2 := by
      have anti : AntitoneOn
          (fun t => q t - (q₀ / S.h * v * t - S.g * S.c * t ^ 2 / 2)) (Ici 0) := by
        have hd : ∀ x, HasDerivAt (fun t => q t - (q₀ / S.h * v * t - S.g * S.c * t ^ 2 / 2))
            (w x - (q₀ / S.h * v - S.g * S.c * x)) x := by
          intro x
          have h1 := (hasDerivAt_id' x).const_mul (q₀ / S.h * v)
          have h2 := (((hasDerivAt_id' x).fun_pow 2).const_mul (S.g * S.c)).div_const 2
          exact ((dq x).fun_sub (h1.fun_sub h2)).congr_deriv (by norm_num; ring)
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        linarith [wle x (le_of_lt hx)]
      intro t ht
      have := anti self_mem_Ici ht ht
      simp only [hq0] at this
      norm_num at this
      linarith
    -- by this time it would have fallen back
    let t₁ := ε + 2 * (q₀ / S.h * v) / (S.g * S.c)
    have ht₁ : 0 < 2 * (q₀ / S.h * v) / (S.g * S.c) := by positivity
    have hlow := qle t₁ (by simp only [t₁]; linarith)
    refine hne ⟨t₁, by simp only [t₁]; linarith, .inl (hlow.trans ?_)⟩
    have h1 : S.g * S.c * t₁ = S.g * S.c * ε + 2 * (q₀ / S.h * v) := by
      have hg := S.g_pos.ne'
      have hc := S.c_pos.ne'
      simp only [t₁]; field_simp
    have h2 : 0 < t₁ := by simp only [t₁]; linarith
    have h3 : 0 < S.g * S.c * ε := mul_pos hgc hε
    have h4 : S.g * S.c * t₁ ^ 2 = (S.g * S.c * ε + 2 * (q₀ / S.h * v)) * t₁ := by
      rw [← h1]; ring
    have h5 := mul_pos h3 h2
    rw [h4]; linarith
  have bdd : BddBelow done := ⟨ε, fun _ ht => ht.1⟩
  have hτ := closed.csInf_mem nonempty bdd
  set τ := sInf done with hτdef
  have τpos : 0 < τ := hε.trans_le hτ.1
  have between : ∀ t ∈ Ioo 0 τ, q t ∈ Ioo q₀ S.h := by
    intro t ht
    by_cases hle : t ≤ ε
    · exact near t ⟨ht.1, hle⟩
    · by_contra hbad
      have : t ∈ done := by
        refine ⟨(not_le.1 hle).le, ?_⟩
        by_contra hno
        push Not at hno
        exact hbad hno
      exact absurd (csInf_le bdd this) (not_le.2 ht.2)
  have mem : q τ ∈ Icc q₀ S.h := by
    have hcl : τ ∈ closure (Ioo 0 τ) := by
      rw [closure_Ioo τpos.ne]; exact ⟨τpos.le, le_rfl⟩
    have hc : IsClosed (q ⁻¹' Icc q₀ S.h) := isClosed_Icc.preimage cq
    exact hc.closure_subset_iff.2 (fun t ht => Ioo_subset_Icc_self (between t ht)) hcl
  refine ⟨q, w, fun t => -(S.g * ((S.h - q t) + S.c * q t) / S.h), τ, τpos, hq0, ?_,
    fun t _ => (dq t).hasDerivWithinAt, fun t _ => (dw t).hasDerivWithinAt,
    fun t _ => S.newton_of_accel (q t), between, ?_⟩
  · refine ⟨S.massIn q₀ * (w 0 - 0), ?_, rfl⟩
    rw [hw0]; unfold massIn massOut; field_simp; ring
  · rcases hτ.2 with h | h
    · exact .inr (le_antisymm h mem.1)
    · exact .inl (le_antisymm mem.2 h)

end Setup

/-! ## Numbers for the picture -/

/-- A 1 m cube of any mass, Earth's gravity, and a blue portal tilted at 45 degrees. -/
noncomputable def picture (m : ℝ) (hm : 0 < m) : Setup where
  m := m
  h := 1
  g := 9.81
  c := 1 / √2
  m_pos := hm
  h_pos := by norm_num
  g_pos := by norm_num
  c_pos := by positivity
  c_le_one := by
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 (by norm_num)

theorem cos_bounds : 0.7071 < 1 / √2 ∧ 1 / √2 < 0.7072 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor
  · rw [lt_div_iff₀ h2, mul_comm, ← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ h2, mul_comm, ← div_lt_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num

/-- If the portal stops dead halfway down the cube, the piston must have been going at about
5.5 m/s for the cube to make it out, whatever its mass. -/
theorem picture_threshold (m : ℝ) (hm : 0 < m) :
    5.5 < (picture m hm).threshold (1 / 2) ∧ (picture m hm).threshold (1 / 2) < 5.6 := by
  obtain ⟨h1, h2⟩ := cos_bounds
  rw [Setup.threshold_eq _ (by norm_num)]
  simp only [picture]
  constructor
  · have : 2.75 < √(9.81 * ((1 - 1 / 2) ^ 2 + 1 / √2 * (1 ^ 2 - (1 / 2) ^ 2)) / 1) :=
      Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
    norm_num at *; linarith
  · have : √(9.81 * ((1 - 1 / 2) ^ 2 + 1 / √2 * (1 ^ 2 - (1 / 2) ^ 2)) / 1) < 2.8 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num at *; linarith)
    norm_num at *; linarith

/-- At 10 m/s, stopping dead halfway still launches the cube, at between 4.1 and 4.2 m/s. -/
theorem picture_exitSpeed (m : ℝ) (hm : 0 < m) :
    4.1 < (picture m hm).exitSpeed (1 / 2) 10 ∧ (picture m hm).exitSpeed (1 / 2) 10 < 4.2 := by
  obtain ⟨h1, h2⟩ := cos_bounds
  simp only [Setup.exitSpeed, Setup.U, picture]
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num at *; linarith)

/-- The gently braking piston of `PortalCalculus.braking` (2 m/s²) really does leave the cube
sitting on the platform for the whole crossing, so the plop in `PortalCalculus.braking_is_A` is
physically possible. -/
theorem braking_stays_seated (m : ℝ) (hm : 0 < m) :
    ∀ t ∈ Icc PortalCalculus.braking.t₀ PortalCalculus.braking.T,
      ∃ pull N, 0 ≤ N ∧ (picture m hm).Newton (1 - PortalCalculus.braking.z t) (-2) 0 pull N := by
  intro t ht
  have hz := PortalCalculus.braking.z_mem ht
  have hh : PortalCalculus.braking.h = 1 := rfl
  rw [hh] at hz
  refine ((picture m hm).seated_throughout_iff 2).2 ?_ _ ⟨by linarith [hz.2], ?_⟩
  · have := cos_bounds.1
    simp only [picture]; norm_num at *; linarith
  · change 1 - _ ≤ (1 : ℝ); linarith [hz.1]

end PortalDynamics

#print axioms PortalDynamics.Setup.seated_throughout_iff
#print axioms PortalDynamics.Setup.portal_supplies_energy
#print axioms PortalDynamics.Setup.yank_energy
#print axioms PortalDynamics.Setup.SuddenStop.flies_out
#print axioms PortalDynamics.Setup.SuddenStop.exitSpeed_pos
#print axioms PortalDynamics.Setup.SuddenStop.falls_back
#print axioms PortalDynamics.Setup.SuddenStop.drifts
#print axioms PortalDynamics.Setup.seated_with_grip_iff
#print axioms PortalDynamics.Setup.held_through_stop
#print axioms PortalDynamics.Setup.sudden_stop_exists
#print axioms PortalDynamics.picture_threshold
#print axioms PortalDynamics.picture_exitSpeed
#print axioms PortalDynamics.braking_stays_seated
