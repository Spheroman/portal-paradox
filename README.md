# The portal paradox: it's B

[![Proof](https://github.com/Spheroman/portal-paradox/actions/workflows/proof.yml/badge.svg)](https://github.com/Spheroman/portal-paradox/actions/workflows/proof.yml)

![An orange portal on a piston drops onto a cube on a platform. Option A: the cube plops out of the blue portal. Option B: the cube flies out.](paradox.png)

An orange portal on a piston slams down over a cube sitting still on a platform. What does the cube do when it comes out of the blue portal?

- **A.** It plops out and stops.
- **B.** It shoots out.

**It's B.** This repo has a proof in [Lean 4](https://lean-lang.org), a language where a computer checks every step. The badge above is GitHub re-checking it.

## The argument

![The cube is zero, half, then fully out of the blue portal as the orange portal passes over it](diagram.svg)

Call the piston's speed *v* and the cube's height *h*.

1. The orange portal takes a time of *h / v* to pass over the cube.
2. When it reaches the top of the cube, none of the cube is out of the blue portal. When it reaches the platform, all of the cube is out.
3. So in a time of *h / v*, the top of the cube moved a distance of *h* away from the blue portal. That is a speed of *v*.
4. The cube is already moving at speed *v* as it comes out. Nothing stops it, so it keeps going.

A cube that isn't moving can't come out of the blue portal at all.

## What the proof assumes

The cube leaving at the piston's speed is **not** an assumption. It is what gets proved. The assumptions about the cube are:

| Name in the code | Meaning |
| --- | --- |
| `seam` | A slice of the cube going through the orange portal is at the blue portal at that same instant. |
| `rigid` | The part that has come out isn't squashed or stretched. |
| `inertia` | Once the cube is fully out, it keeps the velocity it was coming out with. |

The piston moves at a constant speed until it reaches the platform, and the blue portal doesn't move.

## What gets proved

| Theorem | Meaning |
| --- | --- |
| `emerges_at_piston_speed` | The cube comes out at the piston's speed. This uses only `seam` and `rigid`. |
| `correct_answer` | B is true and A is false. |
| `emergence_exists` | The assumptions don't contradict each other, so the result isn't an empty one. |

```lean
theorem correct_answer {S : Scene R} {pos : R → R → Vec R} (E : Emergence S pos)
    (a : Answer) : a.Holds S pos ↔ a = .B
```

The whole proof is in [PortalParadox.lean](PortalParadox.lean).

## "But..."

**"The cube wasn't moving, so it has no momentum."** It wasn't moving relative to the platform. Relative to the orange portal it was moving at *v*, and it has to come out of the blue portal at that same rate or it would be squashed.

**"The piston stops when it hits the platform."** By then the whole cube is through and already moving at *v*. The piston stopping doesn't touch it.

**"Where does the energy come from?"** The proof doesn't say. Portals also let you fall forever between a floor and a ceiling, so they already break conservation of energy.

**"Portals aren't real."** True. Lean checks that B follows from the assumptions, not that real portals would obey them. To get A, you have to say which assumption is wrong.

**"What about gravity?"** It is left out after the cube exits. It would curve the cube's path, and with a very slow piston B would look a lot like a plop.

## Check it yourself

[Install Lean](https://lean-lang.org/install/), then:

```sh
git clone https://github.com/Spheroman/portal-paradox
cd portal-paradox
lake build
```

It doesn't use Mathlib or any other library. The build prints the axioms the proof relies on, which are Lean's three standard ones.
