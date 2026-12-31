import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The portal paradox, with derivatives and gravity

`PortalParadox.lean` settles the case of a piston moving at constant speed, without gravity.
Here the piston may speed up or slow down however it likes, velocities are honest derivatives,
and gravity acts on the cube once it is out.

What matters is the *closing speed*: how fast the orange portal and the cube approach each other.
While the cube sits on the platform, that is just the speed of the piston.

The result: the cube leaves at exactly the closing speed at the moment the last of the cube goes
through. So the answer is B whenever they are still closing at that moment, and A only if the
closing speed has dropped to zero by then.

A piston that brakes to a stop is not enough for A. The part of the cube that is already out has
inertia, and if the piston brakes hard, that part pulls the rest up off the platform. Then the
closing speed is not zero, and the answer is still B. This file does not work out when the cube
lifts off; the closing speed is an input.

The physical assumptions are the fields of `Emergence`:

* `seam`    : a slice crossing the orange portal is, at that instant, at the blue portal;
* `rigid`   : the part of the cube that is out is not squashed or stretched;
* `no_kick` : the cube always has a velocity. In particular it does not jump at the moment
              the cube comes free, which is what an infinitely hard kick would do;
* `free`    : once the cube is out, its acceleration is gravity and nothing else.
-/

open Set

namespace PortalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scene. Heights are measured from the bottom of the cube, so nothing here requires the cube
to stay on the platform. -/
structure Scene (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- height of the cube -/
  h : ℝ
  /-- the instant the orange portal reaches the top of the cube -/
  t₀ : ℝ
  /-- the instant the orange portal reaches the bottom of the cube -/
  T : ℝ
  /-- height of the orange portal above the bottom of the cube -/
  z : ℝ → ℝ
  /-- closing speed of the portal and the cube (the piston's speed, if the cube stays put) -/
  v : ℝ → ℝ
  /-- position of the blue portal -/
  blue : E
  /-- unit normal pointing out of the blue portal -/
  n : E
  /-- acceleration due to gravity -/
  g : E
  t₀_lt_T : t₀ < T
  z_start : z t₀ = h
  z_end : z T = 0
  /-- the portal never backs off from the cube -/
  z_anti : AntitoneOn z (Icc t₀ T)
  /-- `v` really is the closing speed -/
  z_deriv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z (-v t) (Icc t₀ T) t
  norm_n : ‖n‖ = 1

/-- The times at which the slice of the cube at height `s` is on the blue side while the
orange portal is still passing over the cube. -/
def Scene.emerging (S : Scene E) (s : ℝ) : Set ℝ := {t ∈ Icc S.t₀ S.T | S.z t ≤ s}

/-- `pos t s` is where, on the blue side, the slice originally at height `s` is at time `t`.
`vel t` is the velocity of the cube, measured at its top slice (the first one out). -/
structure Emergence (S : Scene E) (pos : ℝ → ℝ → E) (vel : ℝ → E) : Prop where
  seam : ∀ s ∈ Icc 0 S.h, ∀ t ∈ S.emerging s, S.z t = s → pos t s = S.blue
  rigid : ∀ s ∈ Icc 0 S.h, ∀ s' ∈ Icc 0 S.h, ∀ t,
    (t ∈ S.emerging s ∧ t ∈ S.emerging s') ∨ S.T ≤ t →
    pos t s' - pos t s = (s' - s) • S.n
  no_kick : ∀ t ∈ Ici S.t₀, HasDerivWithinAt (pos · S.h) (vel t) (Ici S.t₀) t
  free : ∀ t ∈ Ici S.T, HasDerivWithinAt vel S.g (Ici S.T) t

/-- The two options in the picture. -/
inductive Answer | A | B
  deriving DecidableEq, Repr

/-- What each option claims about the velocity of every slice at the moment the cube is out. -/
def Answer.Holds (S : Scene E) (pos : ℝ → ℝ → E) : Answer → Prop
  /- *plop*: it comes out with no velocity (and then just falls) -/
  | .A => ∀ s ∈ Icc 0 S.h, HasDerivWithinAt (pos · s) 0 (Ici S.T) S.T
  /- it is launched along the blue portal's normal at some positive speed -/
  | .B => ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc 0 S.h, HasDerivWithinAt (pos · s) (c • S.n) (Ici S.T) S.T

/-! ## Calculus lemmas -/

theorem hasDerivAt_falling_velocity (u g : E) (a t : ℝ) :
    HasDerivAt (fun x => u + (x - a) • g) g t := by
  have h := (((hasDerivAt_id' t).sub_const a).smul_const g).const_add u
  exact h.congr_deriv (one_smul ℝ g)

theorem hasDerivAt_ballistic (p u g : E) (a t : ℝ) :
    HasDerivAt (fun x => p + (x - a) • u + ((x - a) ^ 2 / 2) • g) (u + (t - a) • g) t := by
  have h0 := (hasDerivAt_id' t).sub_const a
  have h1 := (h0.smul_const u).const_add p
  have h2 : HasDerivAt (fun x => (x - a) ^ 2 / 2) (t - a) t :=
    ((h0.fun_pow 2).div_const 2).congr_deriv (by norm_num)
  exact (h1.fun_add (h2.smul_const g)).congr_deriv (by rw [one_smul])

/-- Two functions with the same derivative on `[a, ∞)` that agree at `a` agree on `[a, ∞)`. -/
theorem eq_of_deriv_eq {f k f' : ℝ → E} {a : ℝ}
    (hf : ∀ t ∈ Ici a, HasDerivWithinAt f (f' t) (Ici a) t)
    (hk : ∀ t ∈ Ici a, HasDerivWithinAt k (f' t) (Ici a) t)
    (ha : f a = k a) {t : ℝ} (ht : a ≤ t) : f t = k t := by
  have := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f := fun x => f x - k x) (f' := fun _ => 0)
    (fun x hx => by simpa using (hf x hx).fun_sub (hk x hx)) (by simp)
    (self_mem_Ici : a ∈ Ici a) ht
  simpa [ha, sub_eq_zero] using this

/-! ## Facts about the crossing -/

namespace Scene
variable (S : Scene E)

theorem z_mem {t : ℝ} (ht : t ∈ Icc S.t₀ S.T) : S.z t ∈ Icc 0 S.h := by
  constructor
  · rw [← S.z_end]; exact S.z_anti ht (right_mem_Icc.2 S.t₀_lt_T.le) ht.2
  · rw [← S.z_start]; exact S.z_anti (left_mem_Icc.2 S.t₀_lt_T.le) ht ht.1

theorem h_nonneg : 0 ≤ S.h := by
  have := S.z_mem (left_mem_Icc.2 S.t₀_lt_T.le)
  exact this.1.trans this.2

theorem h_mem : S.h ∈ Icc 0 S.h := ⟨S.h_nonneg, le_rfl⟩

/-- The top slice is out for the whole crossing. -/
theorem emerging_top : S.emerging S.h = Icc S.t₀ S.T := by
  ext t; exact ⟨fun ht => ht.1, fun ht => ⟨ht, (S.z_mem ht).2⟩⟩

theorem n_ne_zero : S.n ≠ 0 := by
  intro h; have := S.norm_n; simp [h] at this

/-- The portal never backs off, so the closing speed is never negative. -/
theorem v_nonneg {t : ℝ} (ht : t ∈ Icc S.t₀ S.T) : 0 ≤ S.v t := by
  have hd := (S.z_deriv t ht).derivWithin (uniqueDiffOn_Icc S.t₀_lt_T t ht)
  have := S.z_anti.derivWithin_nonpos (x := t)
  linarith

end Scene

namespace Emergence
variable {S : Scene E} {pos : ℝ → ℝ → E} {vel : ℝ → E}

/-- While emerging, a slice is exactly as far out of blue as it is above orange. -/
theorem pos_emerging (e : Emergence S pos vel) {s t : ℝ} (hs : s ∈ Icc 0 S.h)
    (ht : t ∈ S.emerging s) : pos t s = S.blue + (s - S.z t) • S.n := by
  have hz := S.z_mem ht.1
  have hq : t ∈ S.emerging (S.z t) := ⟨ht.1, le_rfl⟩
  rw [← e.seam _ hz t hq rfl, ← e.rigid _ hz _ hs t (.inl ⟨hq, ht⟩)]
  abel

/-- **Key step.** Seam and rigidity alone force every slice to emerge at the closing speed
of that very moment. -/
theorem emerging_velocity (e : Emergence S pos vel) {s t : ℝ} (hs : s ∈ Icc 0 S.h)
    (ht : t ∈ S.emerging s) :
    HasDerivWithinAt (pos · s) (S.v t • S.n) (S.emerging s) t := by
  have hz := (S.z_deriv t ht.1).mono (fun _ hx => hx.1 : S.emerging s ⊆ _)
  have := ((hz.const_sub s).smul_const S.n).const_add S.blue
  rw [neg_neg] at this
  exact this.congr (fun x hx => e.pos_emerging hs hx) (e.pos_emerging hs ht)

/-- The cube comes free at the closing speed when the last slice goes through. -/
theorem exit_velocity (e : Emergence S pos vel) : vel S.T = S.v S.T • S.n := by
  have hT : S.T ∈ Icc S.t₀ S.T := right_mem_Icc.2 S.t₀_lt_T.le
  have h1 := e.emerging_velocity S.h_mem (S.emerging_top ▸ hT)
  rw [S.emerging_top] at h1
  have h2 := (e.no_kick S.T S.t₀_lt_T.le).mono (Icc_subset_Ici_self : Icc S.t₀ S.T ⊆ _)
  exact (uniqueDiffOn_Icc S.t₀_lt_T S.T hT).eq_deriv _ h2 h1

/-- Once out, every slice moves with the top one. -/
theorem slice_eq (e : Emergence S pos vel) {s t : ℝ} (hs : s ∈ Icc 0 S.h) (ht : S.T ≤ t) :
    pos t s = pos t S.h + (s - S.h) • S.n := by
  rw [← e.rigid _ S.h_mem _ hs t (.inr ht)]; abel

/-- The velocity of every slice once the cube is out. -/
theorem slice_velocity (e : Emergence S pos vel) {s t : ℝ} (hs : s ∈ Icc 0 S.h) (ht : S.T ≤ t) :
    HasDerivWithinAt (pos · s) (vel t) (Ici S.T) t := by
  have h := ((e.no_kick t (S.t₀_lt_T.le.trans ht)).mono
    (Ici_subset_Ici.2 S.t₀_lt_T.le)).add_const ((s - S.h) • S.n)
  exact h.congr (fun x hx => e.slice_eq hs hx) (e.slice_eq hs ht)

/-- After it is out, the cube's velocity is its exit velocity plus what gravity has added. -/
theorem velocity_after (e : Emergence S pos vel) {t : ℝ} (ht : S.T ≤ t) :
    vel t = S.v S.T • S.n + (t - S.T) • S.g := by
  exact eq_of_deriv_eq (k := fun x => S.v S.T • S.n + (x - S.T) • S.g) (f' := fun _ => S.g)
    e.free (fun x _ => (hasDerivAt_falling_velocity _ _ _ x).hasDerivWithinAt)
    (by simp [e.exit_velocity]) ht

/-- **The flight.** The whole cube follows a ballistic path, launched along the blue portal's
normal at the final closing speed. -/
theorem flight (e : Emergence S pos vel) {s t : ℝ} (hs : s ∈ Icc 0 S.h) (ht : S.T ≤ t) :
    pos t s = pos S.T s + (t - S.T) • (S.v S.T • S.n) + ((t - S.T) ^ 2 / 2) • S.g := by
  refine eq_of_deriv_eq (f := (pos · s)) (f' := vel)
    (k := fun x => pos S.T s + (x - S.T) • (S.v S.T • S.n) + ((x - S.T) ^ 2 / 2) • S.g)
    (fun x hx => e.slice_velocity hs hx) (fun x hx => ?_) (by simp) ht
  rw [e.velocity_after hx]
  exact (hasDerivAt_ballistic _ _ _ _ x).hasDerivWithinAt

/-- A is right exactly when the portal and the cube have stopped closing on each other. -/
theorem A_iff (e : Emergence S pos vel) : Answer.A.Holds S pos ↔ S.v S.T = 0 := by
  have u := uniqueDiffOn_Ici S.T S.T self_mem_Ici
  constructor
  · intro h
    have := u.eq_deriv _ (h _ S.h_mem) (e.slice_velocity S.h_mem le_rfl)
    rw [e.exit_velocity, eq_comm, smul_eq_zero] at this
    exact this.resolve_right S.n_ne_zero
  · intro h s hs
    simpa [e.exit_velocity, h] using e.slice_velocity hs le_rfl

/-- B is right exactly when they are still closing on each other. -/
theorem B_iff (e : Emergence S pos vel) : Answer.B.Holds S pos ↔ 0 < S.v S.T := by
  have u := uniqueDiffOn_Ici S.T S.T self_mem_Ici
  constructor
  · rintro ⟨c, hc, h⟩
    have := u.eq_deriv _ (h _ S.h_mem) (e.slice_velocity S.h_mem le_rfl)
    rw [e.exit_velocity] at this
    rwa [← smul_left_injective ℝ S.n_ne_zero this]
  · intro h
    exact ⟨S.v S.T, h, fun s hs => e.exit_velocity ▸ e.slice_velocity hs le_rfl⟩

/-- There is no third option: exactly one of A and B happens. -/
theorem exactly_one (e : Emergence S pos vel) : ∃! a : Answer, a.Holds S pos := by
  rcases (S.v_nonneg (right_mem_Icc.2 S.t₀_lt_T.le)).eq_or_lt with h | h
  · refine ⟨.A, e.A_iff.2 h.symm, ?_⟩
    rintro (_ | _) ha
    · rfl
    · exact absurd (e.B_iff.1 ha) (by simp [← h])
  · refine ⟨.B, e.B_iff.2 h, ?_⟩
    rintro (_ | _) ha
    · exact absurd (e.A_iff.1 ha) h.ne'
    · rfl

/-- **The answer is B**, and only B, whenever the portal is still closing on the cube
as the last of it goes through, as it is when the piston slams down. -/
theorem correct_answer (e : Emergence S pos vel) (slams : 0 < S.v S.T) (a : Answer) :
    a.Holds S pos ↔ a = .B := by
  cases a
  · simp [e.A_iff, slams.ne']
  · simp [e.B_iff, slams]

end Emergence

/-- The assumptions are consistent: every scene has a motion satisfying them. -/
theorem emergence_exists (S : Scene E) : ∃ pos vel, Emergence S pos vel := by
  classical
  -- `base` is the path of the slice at height 0 (extended back to before it is out)
  let before : ℝ → E := fun t => S.blue + (-S.z t) • S.n
  let after : ℝ → E := fun t =>
    S.blue + (t - S.T) • (S.v S.T • S.n) + ((t - S.T) ^ 2 / 2) • S.g
  let velAfter : ℝ → E := fun t => S.v S.T • S.n + (t - S.T) • S.g
  let base : ℝ → E := fun t => if t ≤ S.T then before t else after t
  let vel : ℝ → E := fun t => if t ≤ S.T then S.v t • S.n else velAfter t
  have base_le : ∀ t ≤ S.T, base t = before t := fun t ht => ite_eq_left ht
  have base_ge : ∀ t, S.T ≤ t → base t = after t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simp [base, before, after, S.z_end]
    · exact ite_eq_right ht.not_ge
  have vel_le : ∀ t ≤ S.T, vel t = S.v t • S.n := fun t ht => ite_eq_left ht
  have vel_ge : ∀ t, S.T ≤ t → vel t = velAfter t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simp [vel, velAfter]
    · exact ite_eq_right ht.not_ge
  have dbefore : ∀ t ∈ Icc S.t₀ S.T, HasDerivWithinAt base (vel t) (Icc S.t₀ S.T) t := by
    intro t ht
    have := (((S.z_deriv t ht).neg).smul_const S.n).const_add S.blue
    rw [neg_neg] at this
    rw [vel_le t ht.2]
    exact this.congr (fun x hx => base_le x hx.2) (base_le t ht.2)
  have dafter : ∀ t ∈ Ici S.T, HasDerivWithinAt base (vel t) (Ici S.T) t := by
    intro t ht
    rw [vel_ge t ht]
    have h : HasDerivWithinAt after (velAfter t) (Ici S.T) t :=
      (hasDerivAt_ballistic _ _ _ _ t).hasDerivWithinAt
    exact h.congr (fun x hx => base_ge x hx) (base_ge t ht)
  have dbase : ∀ t ∈ Ici S.t₀, HasDerivWithinAt base (vel t) (Ici S.t₀) t := by
    intro t ht
    rcases lt_trichotomy t S.T with h | rfl | h
    · refine (dbefore t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin ?_
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds h)
    · rw [← Icc_union_Ici_eq_Ici S.t₀_lt_T.le]
      exact (dbefore _ ⟨ht, le_rfl⟩).union (dafter _ self_mem_Ici)
    · exact ((dafter t h.le).hasDerivAt (Ici_mem_nhds h)).hasDerivWithinAt
  refine ⟨fun t s => base t + s • S.n, vel, ?_, ?_, ?_, ?_⟩
  · intro s _ t ht hz
    simp only [base_le t ht.1.2, before, hz]
    module
  · intro s _ s' _ t _
    module
  · intro t ht
    exact (dbase t ht).add_const _
  · intro t ht
    have : HasDerivWithinAt velAfter S.g (Ici S.T) t :=
      (hasDerivAt_falling_velocity _ _ _ t).hasDerivWithinAt
    exact this.congr (fun x hx => vel_ge x hx) (vel_ge t ht)

/-! ## The picture, and a piston that brakes -/

/-- The plane of the picture. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 45 degrees, up and to the right. -/
noncomputable def diagonal : Plane := !₂[1 / √2, 1 / √2]

theorem norm_diagonal : ‖diagonal‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [diagonal, Fin.sum_univ_two]
  norm_num

/-- The picture: a 1 m cube, a piston at a steady 10 m/s, and Earth's gravity. -/
noncomputable def picture : Scene Plane where
  h := 1
  t₀ := 0
  T := 1 / 10
  z t := 1 - 10 * t
  v _ := 10
  blue := 0
  n := diagonal
  g := !₂[0, -9.81]
  t₀_lt_T := by norm_num
  z_start := by norm_num
  z_end := by norm_num
  z_anti := fun a _ b _ hab => by dsimp only; linarith
  z_deriv t _ := by
    simpa using (((hasDerivAt_id t).const_mul (10 : ℝ)).const_sub 1).hasDerivWithinAt
  norm_n := norm_diagonal

/-- The same, but the piston brakes gently (at 2 m/s²) and comes to rest exactly at the platform,
with the cube staying seated. That the cube stays seated is part of the description here, not
something proved. It is reasonable because gravity can slow the cube by at least
9.81 / √2 ≈ 6.9 m/s² here. With harder braking than that, the cube could lift off. -/
noncomputable def braking : Scene Plane where
  h := 1
  t₀ := 0
  T := 1
  z t := (1 - t) ^ 2
  v t := 2 * (1 - t)
  blue := 0
  n := diagonal
  g := !₂[0, -9.81]
  t₀_lt_T := by norm_num
  z_start := by norm_num
  z_end := by norm_num
  z_anti := fun a ha b hb hab => by
    dsimp only
    have := ha.2; have := hb.2
    nlinarith
  z_deriv t _ :=
    ((((hasDerivAt_id' t).const_sub 1).fun_pow 2).congr_deriv (by norm_num)).hasDerivWithinAt
  norm_n := norm_diagonal

/-- In the picture, the answer is B. -/
theorem picture_is_B {pos vel} (e : Emergence picture pos vel) (a : Answer) :
    a.Holds picture pos ↔ a = .B :=
  e.correct_answer (by norm_num [picture]) a

/-- With the gently braking piston and a seated cube, A holds. -/
theorem braking_is_A {pos vel} (e : Emergence braking pos vel) : Answer.A.Holds braking pos :=
  e.A_iff.2 (by norm_num [braking])

end PortalCalculus

#print axioms PortalCalculus.Emergence.correct_answer
#print axioms PortalCalculus.Emergence.flight
#print axioms PortalCalculus.emergence_exists
#print axioms PortalCalculus.picture_is_B
#print axioms PortalCalculus.braking_is_A
