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

## The two proofs

| File | Piston | Gravity | Uses |
| --- | --- | --- | --- |
| [PortalParadox.lean](PortalParadox.lean) | Constant speed | No | Algebra only, no libraries |
| [PortalCalculus.lean](PortalCalculus.lean) | Can speed up or slow down, and the cube can lift off | Yes | Derivatives, from [Mathlib](https://github.com/leanprover-community/mathlib4) |

The second one gives a sharper answer:

> The cube leaves at exactly the speed at which the orange portal and the cube are closing on each other when the last of the cube goes through.

While the cube sits on the platform, that is the piston's speed. So when the piston slams down, it's B.

To get A, the closing speed has to drop to zero just as the cube finishes going through. Stopping the piston is not enough. The part of the cube that is already out has inertia, so if the piston brakes hard, that part pulls the rest up off the platform and the cube still flies out. You only get a plop if the piston brakes gently enough for gravity to keep the cube on the platform, or if something holds the cube down.

## What the proofs assume

The cube leaving at the piston's speed is **not** an assumption. It is what gets proved. These are the assumptions about the cube:

| Name in the code | Meaning |
| --- | --- |
| `seam` | A slice of the cube going through the orange portal is at the blue portal at that same instant. |
| `rigid` | The part that has come out isn't squashed or stretched. |
| `inertia` (first proof) | Once the cube is fully out, it keeps the velocity it was coming out with. |
| `no_kick` (second proof) | The cube's velocity doesn't suddenly jump at the moment it comes free. |
| `free` (second proof) | Once the cube is out, gravity is the only thing accelerating it. |

The blue portal doesn't move. In the first proof, the cube stays on the platform while the portal passes over it. The second proof doesn't need that, because it measures the portal's height from the bottom of the cube. It takes the closing speed as given, and doesn't work out when a cube would lift off.

## What gets proved

In `PortalCalculus.lean`:

| Theorem | Meaning |
| --- | --- |
| `emerging_velocity` | Each slice comes out at the closing speed at that moment. This uses only `seam` and `rigid`. |
| `flight` | After that, the cube follows an ordinary ballistic path, launched at the final closing speed. |
| `B_iff` | B happens exactly when the portal and the cube are still closing on each other at the end. |
| `A_iff` | A happens exactly when they have stopped closing by the end. |
| `correct_answer` | If the piston slams down, B is true and A is false. |
| `picture_is_B` | The same for a scene like the picture: a 1 m cube, a 10 m/s piston, a 45° portal and Earth's gravity. |
| `braking_is_A` | An example where the cube does plop: a gently braking piston, with the cube staying on the platform. |
| `emergence_exists` | The assumptions don't contradict each other, so the results aren't empty ones. |

```lean
theorem correct_answer (e : Emergence S pos vel) (slams : 0 < S.v S.T) (a : Answer) :
    a.Holds S pos ↔ a = .B
```

## "But..."

**"The cube wasn't moving, so it has no momentum."** It wasn't moving relative to the platform. Relative to the orange portal it was moving at *v*, and it has to come out of the blue portal at that same rate or it would be squashed.

**"The piston stops when it hits the platform."** By then the whole cube is through and already moving at *v*. The piston stopping doesn't touch it. What matters is the piston's speed just before it hits.

**"Where does the energy come from?"** The proofs don't say. Portals also let you fall forever between a floor and a ceiling, so they already break conservation of energy.

**"Portals aren't real."** True. Lean checks that B follows from the assumptions, not that real portals would obey them. To get A, you have to say which assumption is wrong.

**"What about gravity?"** The second proof includes it. Gravity curves the cube's path after it comes out, but the cube is still launched. With a very slow piston, B would look a lot like a plop.

## Check it yourself

[Install Lean](https://lean-lang.org/install/), then:

```sh
git clone https://github.com/Spheroman/portal-paradox
cd portal-paradox
lake exe cache get   # downloads a prebuilt Mathlib, several GB
lake build
```

To check only the first proof, skip the download and run `lean PortalParadox.lean`.

The build prints the axioms each proof relies on, which are Lean's three standard ones.
