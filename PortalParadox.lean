/-
# The portal paradox

An orange portal on a piston slams down over a cube resting on a platform.
Does the cube (A) plop out of the blue portal, or (B) shoot out?

We do NOT assume "the cube leaves with the piston's speed"; that is derived.
The physical assumptions are the fields of `Emergence`:

* `seam`    : a slice of the cube crossing the orange portal is, at that instant,
              at the blue portal;
* `rigid`   : the part that has emerged is not squashed or stretched;
* `inertia` : once fully out, the cube keeps the velocity it was emerging with.

Gravity is ignored after exit (it bends the path in B, but does not stop the launch).
Core Lean only, no Mathlib. Everything is over an arbitrary ordered field.
See `PortalCalculus.lean` for a version with derivatives, a varying piston speed and gravity.
-/

namespace PortalParadox

open Lean.Grind Std

/-- Vectors in the plane of the picture. -/
@[ext] structure Vec (R : Type) where
  x : R
  y : R

section
variable {R : Type} [Field R]

instance : Add (Vec R) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Sub (Vec R) := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩
instance : HMul R (Vec R) (Vec R) := ⟨fun c a => ⟨c * a.x, c * a.y⟩⟩

@[simp, grind =] theorem add_x (a b : Vec R) : (a + b).x = a.x + b.x := rfl
@[simp, grind =] theorem add_y (a b : Vec R) : (a + b).y = a.y + b.y := rfl
@[simp, grind =] theorem sub_x (a b : Vec R) : (a - b).x = a.x - b.x := rfl
@[simp, grind =] theorem sub_y (a b : Vec R) : (a - b).y = a.y - b.y := rfl
@[simp, grind =] theorem mul_x (c : R) (a : Vec R) : (c * a).x = c * a.x := rfl
@[simp, grind =] theorem mul_y (c : R) (a : Vec R) : (c * a).y = c * a.y := rfl
end

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The scene. Heights are measured from the platform, on which the cube sits at rest. -/
structure Scene (R : Type) [Field R] [LE R] [LT R] where
  /-- piston speed (downwards) -/
  v : R
  /-- height of the cube -/
  h : R
  /-- the instant the orange portal reaches the platform -/
  T : R
  /-- position of the blue portal -/
  blue : Vec R
  /-- unit normal pointing out of the blue portal -/
  n : Vec R
  v_pos : 0 < v
  h_pos : 0 < h
  n_unit : n.x * n.x + n.y * n.y = 1

/-- Height of the orange portal at time `t`, up to the impact time `T`. -/
def Scene.orange (S : Scene R) (t : R) : R := S.v * (S.T - t)

/-- At time `t` the portal is still at or above the platform and has already swallowed
the slice of the cube at height `s`, so that slice is on the blue side. -/
def Scene.Emerging (S : Scene R) (t s : R) : Prop :=
  0 ≤ S.orange t ∧ S.orange t ≤ s ∧ s ≤ S.h

/-- `u` is the (constant) velocity of the emerging part of the cube. -/
def EmergesWith (S : Scene R) (pos : R → R → Vec R) (u : Vec R) : Prop :=
  ∀ s t t', S.Emerging t s → S.Emerging t' s → pos t' s - pos t s = (t' - t) * u

/-- `pos t s` is where, on the blue side, the slice originally at height `s` is at time `t`. -/
structure Emergence (S : Scene R) (pos : R → R → Vec R) : Prop where
  seam : ∀ t s, S.Emerging t s → S.orange t = s → pos t s = S.blue
  rigid : ∀ t s s', S.Emerging t s → S.Emerging t s' →
    pos t s' - pos t s = (s' - s) * S.n
  inertia : ∀ u, EmergesWith S pos u →
    ∀ t s, S.T ≤ t → 0 ≤ s → s ≤ S.h → pos t s = pos S.T s + (t - S.T) * u

/-- The two options in the picture. -/
inductive Answer | A | B
  deriving DecidableEq, Repr

/-- What each option claims about the cube once it is through. -/
def Answer.Holds (S : Scene R) (pos : R → R → Vec R) : Answer → Prop
  /- *plop*: it just stays where it came out -/
  | .A => ∀ t s, S.T ≤ t → 0 ≤ s → s ≤ S.h → pos t s = pos S.T s
  /- it flies off along the blue portal's normal at some positive speed -/
  | .B => ∃ c : R, 0 < c ∧ ∀ t s, S.T ≤ t → 0 ≤ s → s ≤ S.h →
      pos t s = pos S.T s + (c * (t - S.T)) * S.n

/-- While emerging, a slice sits exactly as far out of blue as it is above orange. -/
theorem pos_emerging {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos)
    {t s : R} (hs : S.Emerging t s) :
    pos t s = S.blue + (s - S.orange t) * S.n := by
  have hq : S.Emerging t (S.orange t) := by
    unfold Scene.Emerging at *; grind
  have h1 := E.seam t _ hq rfl
  have h2 := E.rigid t _ s hq hs
  have hx := congrArg Vec.x h2
  have hy := congrArg Vec.y h2
  ext <;> grind

/-- **Key step.** Seam + rigidity alone force the cube to emerge at the piston's speed. -/
theorem emerges_at_piston_speed {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos) :
    EmergesWith S pos (S.v * S.n) := by
  intro s t t' ht ht'
  rw [pos_emerging E ht, pos_emerging E ht']
  ext <;> simp [Scene.orange] <;> grind

/-- After impact, the cube keeps going at the piston's speed. -/
theorem launch {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos)
    {t s : R} (ht : S.T ≤ t) (h0 : 0 ≤ s) (h1 : s ≤ S.h) :
    pos t s = pos S.T s + (S.v * (t - S.T)) * S.n := by
  rw [E.inertia _ (emerges_at_piston_speed E) t s ht h0 h1]
  ext <;> simp <;> grind

theorem B_holds {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos) :
    Answer.B.Holds S pos :=
  ⟨S.v, S.v_pos, fun _ _ ht h0 h1 => launch E ht h0 h1⟩

theorem A_fails {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos) :
    ¬ Answer.A.Holds S pos := by
  intro hA
  have hv := S.v_pos
  have hh := S.h_pos
  have hn := S.n_unit
  have ht : S.T ≤ S.T + 1 := by grind
  have h0 : (0 : R) ≤ 0 := by grind
  have h1 : (0 : R) ≤ S.h := by grind
  have e := (launch E ht h0 h1).symm.trans (hA _ _ ht h0 h1)
  have ex := congrArg Vec.x e
  have ey := congrArg Vec.y e
  simp only [add_x, add_y, mul_x, mul_y] at ex ey
  have nx : S.n.x = 0 := by grind
  have ny : S.n.y = 0 := by grind
  grind

/-- **The answer is B**, and only B. -/
theorem correct_answer {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos)
    (a : Answer) : a.Holds S pos ↔ a = .B := by
  cases a
  · simp [A_fails E]
  · simp [B_holds E]

/-- The assumptions are consistent: every scene has a motion satisfying them,
so `correct_answer` is not vacuous. -/
theorem emergence_exists (S : Scene R) : ∃ pos, Emergence S pos := by
  refine ⟨fun t s => S.blue + (s - S.orange t) * S.n, ?_, ?_, ?_⟩
  · intro t s _ h
    ext <;> simp <;> grind
  · intro t s s' _ _
    ext <;> simp <;> grind
  · intro u hu t s _ _ _
    have hv := S.v_pos
    have hh := S.h_pos
    -- compare the top slice at the start and at the end of the crossing to pin down `u`
    have hd : S.v * (S.h / S.v) = S.h := by grind
    have a1 : S.Emerging (S.T - S.h / S.v) S.h := by
      unfold Scene.Emerging Scene.orange; grind
    have a2 : S.Emerging S.T S.h := by
      unfold Scene.Emerging Scene.orange; grind
    have e := hu _ _ _ a1 a2
    have ex := congrArg Vec.x e
    have ey := congrArg Vec.y e
    simp only [Scene.orange, add_x, add_y, sub_x, sub_y, mul_x, mul_y] at ex ey
    have ux : u.x = S.v * S.n.x := by grind
    have uy : u.y = S.v * S.n.y := by grind
    ext <;> simp [Scene.orange, ux, uy] <;> grind

/-- A concrete instance over `Rat`, with blue facing up and to the right. -/
def picture : Scene Rat where
  v := 10
  h := 1
  T := 0
  blue := ⟨0, 0⟩
  n := ⟨3/5, 4/5⟩
  v_pos := by decide
  h_pos := by decide
  n_unit := by decide +kernel

example : ∃ pos, Emergence picture pos ∧ Answer.B.Holds picture pos ∧
    ¬ Answer.A.Holds picture pos :=
  let ⟨pos, E⟩ := emergence_exists picture
  ⟨pos, E, B_holds E, A_fails E⟩

end PortalParadox

#print axioms PortalParadox.correct_answer
#print axioms PortalParadox.emergence_exists
