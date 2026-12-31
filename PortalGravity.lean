import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Portals that bend gravity, and what a sudden stop does

The other files use the gravity of the game: straight down everywhere, switching direction at the
portal. Here a portal is a place where space is joined to itself, like a wormhole. Then the surface
we draw for it is only a choice of where to cut, and physics should not depend on that choice.
This file was prompted by the video "Portals must bend gravity, actually" by optozorax.

**Gravity, with portals that stay still**
* `energy_conserved` : if the gravitational potential matches across the portals, no trip through
  them, however long, gains or loses energy.
* `game_speed`       : with the game's gravity, the endless fall gains the same energy every lap.
* `endless_fall_is_weightless` : with matching gravity, there is no gravity in that loop at all.
* `matched_shape_free` : matching gravity does not care where the portal's surface is drawn.

**Moving portals**
* `laws_agree_iff`   : the two sides agree about which objects are moving freely exactly when the
  portal is not accelerating.
* `field_needed`     : for an accelerating portal, they agree only if gravity differs between the
  sides by exactly the portal's acceleration.

**The sudden stop**
* `flat_gives_B`, `dome_gives_A` : the answer depends on the shape of the surface.
* `every_answer`     : by choosing the shape, you can get any speed between A and B.
* `no_shape_free_answer` : so no answer at all is independent of the shape.
* `clear_gives_B`    : if the cube is well clear of the portal before the stop, every shape gives B.

What is not here: a proof that a matching potential exists for a given arrangement of portals and
masses (that means solving Poisson's equation on the joined-up space), and any theory of what an
accelerating portal does to the space around it.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace Topology

namespace PortalGravity

/-! ## Portals that stay still -/

section Still

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A world with portals. It is made of regions (for example, the space above and the space below a
portal), each with its own potential `φ` and gravity `F`. `joins i j L p q` says that the point `p`
of region `i` is the same place as the point `q` of region `j`, and that directions turn by `L`
on the way through. -/
structure World (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  Region : Type
  φ : Region → E → ℝ
  F : Region → E → E
  /-- gravity points down the slope of the potential -/
  slope : ∀ i x, HasFDerivAt (φ i) (-(innerSL ℝ (F i x))) x
  joins : Region → Region → (E ≃ₗᵢ[ℝ] E) → E → E → Prop

/-- The potential agrees on the two sides of every portal. -/
def World.Matched (W : World E) : Prop := ∀ i j L p q, W.joins i j L p q → W.φ i p = W.φ j q

/-- Where an object is, and how fast it is going. -/
structure State (W : World E) where
  region : W.Region
  pos : E
  vel : E

/-- Kinetic plus potential energy, per unit mass. -/
noncomputable def State.energy {W : World E} (s : State W) : ℝ :=
  ‖s.vel‖ ^ 2 / 2 + W.φ s.region s.pos

/-- Any journey made of falling freely and going through portals, in any order, any number of
times. -/
inductive Trip (W : World E) : State W → State W → Prop
  | stay (s) : Trip W s s
  | fall (i) (x v : ℝ → E) (a b : ℝ) (hab : a ≤ b)
      (dx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
      (dv : ∀ t ∈ Icc a b, HasDerivWithinAt v (W.F i (x t)) (Icc a b) t) :
      Trip W ⟨i, x a, v a⟩ ⟨i, x b, v b⟩
  | cross (i j L p q v) (h : W.joins i j L p q) : Trip W ⟨i, p, v⟩ ⟨j, q, L v⟩
  | next {r s t} : Trip W r s → Trip W s t → Trip W r t

/-- Falling freely conserves energy. -/
theorem fall_energy (W : World E) (i : W.Region) {x v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (dx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (dv : ∀ t ∈ Icc a b, HasDerivWithinAt v (W.F i (x t)) (Icc a b) t) :
    ‖v b‖ ^ 2 / 2 + W.φ i (x b) = ‖v a‖ ^ 2 / 2 + W.φ i (x a) := by
  have hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => ‖v t‖ ^ 2 / 2 + W.φ i (x t)) 0 (Icc a b) t := by
    intro t ht
    have h1 := ((dv t ht).norm_sq).div_const 2
    have h2 := (W.slope i (x t)).comp_hasDerivWithinAt t (dx t ht)
    refine (h1.fun_add h2).congr_deriv ?_
    simp [real_inner_comm]
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hd (by simp) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  simpa [sub_eq_zero] using this

/-- Going through a portal changes the energy by the mismatch in the potential. -/
theorem cross_energy (W : World E) (i j : W.Region) (L : E ≃ₗᵢ[ℝ] E) (p q v : E) :
    (State.mk (W := W) j q (L v)).energy
      = (State.mk (W := W) i p v).energy + (W.φ j q - W.φ i p) := by
  simp only [State.energy, LinearIsometryEquiv.norm_map]; ring

/-- **No free energy.** If the potential matches across the portals, energy is the same at the end
of any trip as at the start. -/
theorem energy_conserved {W : World E} (hW : W.Matched) {s t : State W} (h : Trip W s t) :
    t.energy = s.energy := by
  induction h with
  | stay => rfl
  | fall i x v a b hab dx dv => exact fall_energy W i hab dx dv
  | cross i j L p q v h => rw [cross_energy W i j L p q v, hW i j L p q h]; ring
  | next _ _ h1 h2 => rw [h2, h1]

/-- **No perpetual motion machine.** Coming back to where you started, you have the speed you
started with. -/
theorem same_speed_after_loop {W : World E} (hW : W.Matched) {s t : State W} (h : Trip W s t)
    (region : t.region = s.region) (pos : t.pos = s.pos) : ‖t.vel‖ = ‖s.vel‖ := by
  have e := energy_conserved hW h
  simp only [State.energy, region, pos] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- **Where you draw the surface does not matter.** Suppose the two descriptions of a patch of space
near a portal, `p` in region `i` and `L p + c` in region `j`, have the same potential. Then gravity
is the same in both, so it makes no difference on which side of the surface the patch lies. -/
theorem matched_shape_free (W : World E) (i j : W.Region) (L : E ≃ₗᵢ[ℝ] E) (c p : E)
    (same : ∀ᶠ x in 𝓝 p, W.φ i x = W.φ j (L x + c)) :
    W.F j (L p + c) = L (W.F i p) := by
  have hT : HasFDerivAt (fun x => L x + c) (L.toContinuousLinearEquiv : E →L[ℝ] E) p :=
    (L.toContinuousLinearEquiv.hasFDerivAt).add_const c
  have h1 := (W.slope j (L p + c)).comp p hT
  have h2 := (W.slope i p).congr_of_eventuallyEq (Filter.EventuallyEq.symm same)
  have h3 := h1.unique h2
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨u, rfl⟩ := L.surjective w
  have h4 := congrArg (fun f : E →L[ℝ] ℝ => f u) h3
  simp at h4
  simpa using h4

end Still

/-! ### The endless fall -/

/-- One lap of the endless fall with the game's gravity: you leave the ceiling (height `H`) with
downward speed `u`, fall to the floor under constant gravity `g`, and arrive with speed `u'`, which
is also the speed you leave the ceiling with on the next lap. -/
def GameLap (g H u u' : ℝ) : Prop :=
  ∃ (y w : ℝ → ℝ) (τ : ℝ), 0 ≤ τ ∧ y 0 = H ∧ y τ = 0 ∧ w 0 = u ∧ w τ = u' ∧
    (∀ t ∈ Icc 0 τ, HasDerivWithinAt y (-w t) (Icc 0 τ) t) ∧
    ∀ t ∈ Icc 0 τ, HasDerivWithinAt w g (Icc 0 τ) t

theorem game_lap_energy {g H u u' : ℝ} (l : GameLap g H u u') : u' ^ 2 = u ^ 2 + 2 * g * H := by
  obtain ⟨y, w, τ, hτ, y0, yτ, w0, wτ, dy, dw⟩ := l
  have hd : ∀ t ∈ Icc 0 τ,
      HasDerivWithinAt (fun t => w t ^ 2 + 2 * g * y t) 0 (Icc 0 τ) t := fun t ht =>
    (((dw t ht).fun_pow 2).fun_add ((dy t ht).const_mul (2 * g))).congr_deriv (by norm_num; ring)
  have := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hd (by simp) (left_mem_Icc.2 hτ) (right_mem_Icc.2 hτ)
  have e : w τ ^ 2 + 2 * g * y τ = w 0 ^ 2 + 2 * g * y 0 := by
    simpa [sub_eq_zero] using this
  rw [y0, yτ, w0, wτ] at e
  linarith

/-- **The game's gravity gives free energy**: the same amount on every lap. -/
theorem game_speed {g H : ℝ} (u : ℕ → ℝ) (laps : ∀ n, GameLap g H (u n) (u (n + 1))) (n : ℕ) :
    u n ^ 2 = u 0 ^ 2 + n * (2 * g * H) := by
  induction n with
  | zero => simp
  | succ n ih => rw [game_lap_energy (laps n), ih]; push_cast; ring

/-- So there is no limit to the speed you can reach. -/
theorem game_speed_unbounded {g H : ℝ} (hg : 0 < g) (hH : 0 < H) (u : ℕ → ℝ)
    (laps : ∀ n, GameLap g H (u n) (u (n + 1))) (M : ℝ) : ∃ n, M < u n ^ 2 := by
  have hp : 0 < 2 * g * H := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (2 * g * H))
  refine ⟨n, ?_⟩
  rw [game_speed u laps]
  have := (div_lt_iff₀ hp).1 hn
  nlinarith [sq_nonneg (u 0)]

/-- **With matching gravity the endless fall is weightless.** Between a floor portal and a ceiling
portal (wide enough to ignore the edges), with no mass in between, gravity has some constant
strength `g`. If the potential has to match at the floor and the ceiling, that strength is zero. -/
theorem endless_fall_is_weightless {g H : ℝ} (hH : 0 < H) (φ : ℝ → ℝ)
    (slope : ∀ y ∈ Icc 0 H, HasDerivWithinAt φ g (Icc 0 H) y) (matched : φ 0 = φ H) : g = 0 := by
  have hd : ∀ y ∈ Icc 0 H, HasDerivWithinAt (fun y => φ y - g * y) 0 (Icc 0 H) y := fun y hy =>
    ((slope y hy).fun_sub ((hasDerivAt_id' y).hasDerivWithinAt.const_mul g)).congr_deriv (by ring)
  have := (convex_Icc 0 H).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hd (by simp) (left_mem_Icc.2 hH.le) (right_mem_Icc.2 hH.le)
  have e : φ H - g * H = φ 0 - g * 0 := by simpa [sub_eq_zero] using this
  have : g * H = 0 := by rw [matched] at e; linarith
  exact (mul_eq_zero.1 this).resolve_right hH.ne'

/-! ## Moving portals

Near the portal, the same bit of space can be described from the orange side, by its height `y`, or
from the blue side, by its distance out `y - p`, where `p` is the height of the orange portal. -/

/-- The blue side sees the orange side's velocity plus the portal's. This is why the cube comes out
moving. Here `V` is the downward speed of the portal. -/
theorem blue_velocity {y p : ℝ → ℝ} {vy V t : ℝ} (hy : HasDerivAt y vy t)
    (hp : HasDerivAt p (-V) t) : HasDerivAt (fun t => y t - p t) (vy + V) t :=
  (hy.fun_sub hp).congr_deriv (by ring)

/-- The accelerations on the two sides differ by the portal's acceleration. -/
theorem blue_acceleration {vy V : ℝ → ℝ} {ay A t : ℝ} (hy : HasDerivAt vy ay t)
    (hV : HasDerivAt V A t) : HasDerivAt (fun t => vy t + V t) (ay + A) t :=
  hy.fun_add hV

/-- **When the two sides agree.** Take an object near the portal, with nothing pushing it. The orange
side says it should have no acceleration, and so does the blue side. These are the same statement
exactly when the portal is not accelerating. -/
theorem laws_agree_iff {V : ℝ → ℝ} {A t : ℝ} (hV : HasDerivAt V A t) :
    (∀ (vy : ℝ → ℝ) (ay ab : ℝ), HasDerivAt vy ay t → HasDerivAt (fun t => vy t + V t) ab t →
      (ay = 0 ↔ ab = 0)) ↔ A = 0 := by
  constructor
  · intro H
    exact (H (fun _ => 0) 0 (0 + A) (hasDerivAt_const t 0)
      (blue_acceleration (hasDerivAt_const t 0) hV)).1 rfl |> fun h => by simpa using h
  · intro hA vy ay ab h1 h2
    have := h2.unique (blue_acceleration h1 hV)
    rw [this, hA, add_zero]

/-- **An accelerating portal needs a gravitational field of its own.** If gravity is `fo` as described
from the orange side and `fb` from the blue side, the two sides agree about falling objects exactly
when the difference is the portal's acceleration. -/
theorem field_needed {V : ℝ → ℝ} {A t fo fb : ℝ} (hV : HasDerivAt V A t) :
    (∀ (vy : ℝ → ℝ) (ay ab : ℝ), HasDerivAt vy ay t → HasDerivAt (fun t => vy t + V t) ab t →
      (ay = fo ↔ ab = fb)) ↔ fb = fo + A := by
  constructor
  · intro H
    have h1 : HasDerivAt (fun x => fo * x) fo t := by
      simpa using (hasDerivAt_id' t).const_mul fo
    exact ((H _ fo (fo + A) h1 (blue_acceleration h1 hV)).1 rfl).symm
  · intro hf vy ay ab h1 h2
    have := h2.unique (blue_acceleration h1 hV)
    rw [this, hf]
    exact ⟨fun h => by rw [h], fun h => by linarith⟩

/-! ## The sudden stop

The portal has been moving at speed `v` and stops dead. The cube, of height `h`, has its near face a
distance `b` out from where a flat portal would be (`b = 0`: the portal has just reached the
platform). The surface actually drawn bulges out by `r` over the width of the cube: `r = 0` is a
flat portal, and a large `r` is a dome that still covers the cube.

Slices beyond the surface count as being on the blue side, and keep the speed `v` they have there.
Slices inside the bulge still count as being on the orange side, where they are at rest. The cube
is rigid, so it shares the momentum. -/

/-- The length of the cube that is beyond the portal's surface. -/
noncomputable def beyond (h b r : ℝ) : ℝ := volume.real (Icc b (b + h) ∩ Ioi r)

/-- `u` is the speed of the cube just after the stop: its momentum is that of the slices beyond the
surface (at speed `v`) plus that of the others (at rest). `m` is the mass of the cube. -/
def Stops (m h b r v u : ℝ) : Prop :=
  m * u = m * (beyond h b r / h) * v + m * ((h - beyond h b r) / h) * 0

theorem beyond_some {h b r : ℝ} (h1 : b ≤ r) (h2 : r ≤ b + h) : beyond h b r = b + h - r := by
  have : Icc b (b + h) ∩ Ioi r = Ioc r (b + h) := by
    ext x; constructor
    · rintro ⟨hx, hr⟩; exact ⟨hr, hx.2⟩
    · rintro ⟨hr, hx⟩; exact ⟨⟨h1.trans hr.le, hx⟩, hr⟩
  rw [beyond, this, Real.volume_real_Ioc_of_le h2]

theorem beyond_all {h b r : ℝ} (hh : 0 < h) (hr : r ≤ b) : beyond h b r = h := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [beyond_some le_rfl (by linarith)]; ring
  · have : Icc b (b + h) ∩ Ioi r = Icc b (b + h) :=
      inter_eq_left.2 fun x hx => hr.trans_le hx.1
    rw [beyond, this, Real.volume_real_Icc_of_le (by linarith)]; ring

theorem beyond_none {h b r : ℝ} (hr : b + h ≤ r) : beyond h b r = 0 := by
  have : Icc b (b + h) ∩ Ioi r = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1⟩, h2⟩; linarith
  rw [beyond, this]; simp

/-- The cube keeps the fraction of the speed given by how much of it is beyond the surface. -/
theorem stops_iff {m h b r v u : ℝ} (hm : 0 < m) :
    Stops m h b r v u ↔ u = beyond h b r / h * v := by
  unfold Stops
  rw [mul_zero, add_zero, mul_assoc]
  exact mul_right_inj' hm.ne'

/-- **A flat portal gives B**: the cube keeps the full speed. -/
theorem flat_gives_B {m h v u : ℝ} (hm : 0 < m) (hh : 0 < h) (s : Stops m h 0 0 v u) : u = v := by
  rw [stops_iff hm, beyond_all hh le_rfl, div_self hh.ne', one_mul] at s
  exact s

/-- **A dome that still covers the cube gives A**: the cube is left at rest. -/
theorem dome_gives_A {m h r v u : ℝ} (hm : 0 < m) (hr : h ≤ r) (s : Stops m h 0 r v u) :
    u = 0 := by
  rw [stops_iff hm, beyond_none (by linarith), zero_div, zero_mul] at s
  exact s

/-- **Every answer in between.** For any speed from 0 (A) to `v` (B), some shape gives it. -/
theorem every_answer {m h v u : ℝ} (hm : 0 < m) (hh : 0 < h) (hv : 0 < v) (hu : u ∈ Icc 0 v) :
    ∃ r ∈ Icc 0 h, Stops m h 0 r v u := by
  have h1 : 0 ≤ u / v := div_nonneg hu.1 hv.le
  have h2 : u / v ≤ 1 := (div_le_one hv).2 hu.2
  have h3 : 0 ≤ h * (1 - u / v) := mul_nonneg hh.le (by linarith)
  have h4 : h * (1 - u / v) ≤ h := by nlinarith
  refine ⟨h * (1 - u / v), ⟨h3, h4⟩, ?_⟩
  rw [stops_iff hm, beyond_some h3 (by linarith)]
  field_simp
  ring

/-- **No answer is right for every shape.** So if a portal's shape must not matter, the rule "each
part of the cube carries on as it was on its own side" cannot survive a sudden stop. Something about
the portal itself has to be added. -/
theorem no_shape_free_answer {m h v : ℝ} (hm : 0 < m) (hh : 0 < h) (hv : 0 < v) :
    ¬ ∃ u, ∀ r, 0 ≤ r → Stops m h 0 r v u := by
  rintro ⟨u, H⟩
  have h1 := flat_gives_B hm hh (H 0 le_rfl)
  have h2 := dome_gives_A hm le_rfl (H h hh.le)
  linarith

/-- **B, whatever the shape**, if the portal keeps moving until the cube is clear of it: no surface
that bulges out by less than the distance to the cube makes any difference. -/
theorem clear_gives_B {m h b r v u : ℝ} (hm : 0 < m) (hh : 0 < h) (clear : r ≤ b)
    (s : Stops m h b r v u) : u = v := by
  rw [stops_iff hm, beyond_all hh clear, div_self hh.ne', one_mul] at s
  exact s

end PortalGravity

#print axioms PortalGravity.energy_conserved
#print axioms PortalGravity.same_speed_after_loop
#print axioms PortalGravity.matched_shape_free
#print axioms PortalGravity.game_speed_unbounded
#print axioms PortalGravity.endless_fall_is_weightless
#print axioms PortalGravity.laws_agree_iff
#print axioms PortalGravity.field_needed
#print axioms PortalGravity.every_answer
#print axioms PortalGravity.no_shape_free_answer
#print axioms PortalGravity.clear_gives_B
