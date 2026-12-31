# The portal paradox: it's B

[![Proof](https://github.com/Spheroman/portal-paradox/actions/workflows/proof.yml/badge.svg)](https://github.com/Spheroman/portal-paradox/actions/workflows/proof.yml)

![An orange portal on a piston drops onto a cube on a platform. Option A: the cube plops out of the blue portal. Option B: the cube flies out.](paradox.png)

An orange portal on a piston slams down over a cube sitting still on a platform. What does the cube do when it comes out of the blue portal?

- **A.** It plops out and stops.
- **B.** It shoots out.

**It's B,** for flat portals like the ones in the picture. This repo has a proof in [Lean 4](https://lean-lang.org), a language where a computer checks every step. The badge above is GitHub re-checking it.

## The argument

![The cube is zero, half, then fully out of the blue portal as the orange portal passes over it](diagram.svg)

Call the piston's speed *v* and the cube's height *h*.

1. The orange portal takes a time of *h / v* to pass over the cube.
2. When it reaches the top of the cube, none of the cube is out of the blue portal. When it reaches the platform, all of the cube is out.
3. So in a time of *h / v*, the top of the cube moved a distance of *h* away from the blue portal. That is a speed of *v*.
4. The cube is already moving at speed *v* as it comes out. Nothing stops it, so it keeps going.

A cube that isn't moving can't come out of the blue portal at all.

![Animation: the portal goes all the way down at 6 m/s, and the cube flies out](animations/slam.gif)

The animations here come from a [physics simulation](animations/simulate.py), not from the Lean proofs. All of them are in [one video](animations/portal-paradox.mp4).

## What if the portal stops partway?

Then it comes down to mass and inertia. The part of the cube that is out is moving. The part still on the platform isn't.

**If the portal stops dead,** the moving part yanks the rest along, and they share the momentum. With half the cube out, the whole cube ends up at half the speed. Then gravity slows it down while the rest is dragged through:

- If the piston was fast enough, the cube still flies out. **It's B.**
- If it was too slow, the cube hops and drops back, still stuck partway through. That's neither A nor B.

![Animation: the portal stops dead halfway at 10 m/s, and the cube still flies out](animations/stop-fast.gif)

![Animation: the portal stops dead halfway at 2 m/s, and the cube hops, lands a little to the right and stays half through](animations/stop-slow.gif)

For a 1 m cube, a 45° blue portal and a portal that stops dead halfway, the dividing line is a piston speed of about 5.5 m/s. At 10 m/s the cube still leaves at more than 4 m/s. The mass of the cube cancels out.

**Gravity acts on both sides.** It pulls the part that is out down the slope of the blue portal, so while the cube is off the platform it also moves sideways, to the right in the picture. That pull is off-centre, so the cube tilts too. The proof covers the sideways movement but treats the cube as staying upright. The simulation includes the tilt. It hardly matters at 10 m/s, but near the dividing line the cube tumbles, so take 5.5 m/s as approximate:

![Animation: the portal stops dead halfway at 4 m/s, and the cube hops, tips over and gets stuck in the portal](animations/stop-medium.gif)

**If the portal brakes gradually,** gravity can hold the cube on the platform while the part that is out slows down with the piston. That works for the whole crossing if the braking is no more than *g* cos *θ*, where *θ* is how far the blue portal is tilted from facing straight up. At 45° that is about 6.9 m/s². If the piston brakes that gently and stops just as it reaches the platform, the cube plops. **That is how you get A.**

![Animation: the portal brakes gently to a stop at the platform, and the cube plops out](animations/brake.gif)

**If the cube is stuck to the platform,** the platform can pull on it as well as push. Then the piston can brake harder before the cube comes loose, and mass matters: a heavier cube is harder to hold. A cube that is truly fixed to the platform never leaves it.

In the picture, the piston slams all the way down, so it's B.

## What if portals bend gravity?

Everything above uses the gravity of the game, where it points straight down everywhere and switches direction at the portal. The video [Portals must bend gravity, actually](https://www.youtube.com/watch?v=DydIhwLrbMk) by optozorax argues that a portal is really a place where space is joined to itself, like a wormhole. Then two things should hold: you can't get free energy, and the shape of the surface you draw for the portal shouldn't matter. `PortalGravity.lean` works through that.

**For portals that stay still, it works.** If the gravitational potential matches on both sides, no trip through the portals gains energy. The endless fall between a floor portal and a ceiling portal becomes weightless. With the game's gravity, you gain the same energy on every lap.

**For a portal that stops suddenly, it isn't enough.** The two sides agree about how things move only while the portal isn't accelerating. When it stops dead, the answer depends on the portal's shape:

- With a **flat** portal, the whole cube is through, and it's **B**.
- With a **dome** that still covers the cube, the cube counts as not through yet, and it's **A**.
- With shapes in between, you can get any speed in between.

So if the shape of a portal really mustn't matter, a sudden stop needs something extra: a theory of what an accelerating portal does to the space around it. This repo doesn't have one. If the portal keeps moving until the cube is clear of it, every shape gives B.

The picture shows a flat portal, and that is what the other proofs assume.

## The four proofs

| File | What it covers | Uses |
| --- | --- | --- |
| [PortalParadox.lean](PortalParadox.lean) | A piston at constant speed, no gravity | Algebra only, no libraries |
| [PortalCalculus.lean](PortalCalculus.lean) | A piston that changes speed, and gravity after the cube is out | Derivatives, from [Mathlib](https://github.com/leanprover-community/mathlib4) |
| [PortalDynamics.lean](PortalDynamics.lean) | Mass, inertia and forces, for a portal that brakes or stops partway | Newton's second law for each part of the cube |
| [PortalGravity.lean](PortalGravity.lean) | Portals that bend gravity, and whether the portal's shape matters | Gravitational potential, and momentum |

## What the proofs assume

The cube leaving at the piston's speed is **not** an assumption. It is what gets proved. The first two proofs assume this about the cube:

| Name in the code | Meaning |
| --- | --- |
| `seam` | A slice of the cube going through the orange portal is at the blue portal at that same instant. |
| `rigid` | The part that has come out isn't squashed or stretched. |
| `inertia` (first proof) | Once the cube is fully out, it keeps the velocity it was coming out with. |
| `no_kick` (second proof) | The cube's velocity doesn't suddenly jump at the moment it comes free. |
| `free` (second proof) | Once the cube is out, gravity is the only thing accelerating it. |

The third proof assumes that the cube is rigid and has the same density throughout, that the pull between its two parts passes through the portal unchanged, that the cube stays upright, and that there is no friction or air. The platform can push but not pull, except in the theorems about a cube that is stuck down.

The first three proofs assume that the portals are flat, so a part of the cube is through as soon as it crosses that flat surface. The [section on bending gravity](#what-if-portals-bend-gravity) shows why that matters.

The blue portal doesn't move in any of them.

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
| `braking_is_A` | A gently braking piston, where the cube does plop. |
| `emergence_exists` | The assumptions don't contradict each other, so the results aren't empty ones. |

In `PortalDynamics.lean`:

| Theorem | Meaning |
| --- | --- |
| `seated_iff`, `seated_throughout_iff` | Exactly how hard the piston can brake before the cube lifts off the platform. |
| `steady_stays_seated` | A piston at constant speed never lifts the cube off. |
| `shared_speed` | If the portal stops dead with half the cube out, the cube keeps half the speed, and so on. |
| `flies_out` | Above the threshold speed, the cube is dragged all the way through. This includes its exit speed. |
| `falls_back` | Below the threshold speed, the cube drops back onto the platform. |
| `drifts` | While it is in the air, the cube also moves sideways, down the slope of the blue portal. |
| `seated_with_grip_iff` | The braking limit when the platform can also pull. |
| `held_through_stop` | What it takes to hold the cube down through a dead stop. |
| `picture_threshold`, `picture_exitSpeed` | The numbers above, for a cube of any mass. |
| `portal_supplies_energy` | The cube's kinetic energy comes from the portal. |
| `sudden_stop_exists` | The motion described really exists, and ends in finite time. |

In `PortalGravity.lean`:

| Theorem | Meaning |
| --- | --- |
| `energy_conserved`, `same_speed_after_loop` | If the potential matches across the portals, there is no free energy, however many portals you go through. |
| `game_speed`, `game_speed_unbounded` | With the game's gravity, the endless fall gets faster without limit. |
| `endless_fall_is_weightless` | With matching gravity, the same loop has no gravity in it. |
| `matched_shape_free` | With matching gravity, the shape of a still portal doesn't matter. |
| `laws_agree_iff`, `field_needed` | The two sides agree about motion only if the portal isn't accelerating, or if it makes a gravitational field of its own. |
| `flat_gives_B`, `dome_gives_A`, `every_answer` | How the portal's shape decides the outcome of a sudden stop. |
| `no_shape_free_answer` | No answer to the sudden stop holds for every shape. |
| `clear_gives_B` | It's B for every shape if the cube is clear of the portal before the stop. |

These proofs don't show that a matching potential exists for every arrangement of portals. That means solving Poisson's equation on the joined-up space, which the video does numerically.

The main result, from `PortalCalculus.lean`. `S.v S.T` is how fast the portal and the cube are closing on each other as the last of the cube goes through:

```lean
theorem correct_answer (e : Emergence S pos vel) (slams : 0 < S.v S.T) (a : Answer) :
    a.Holds S pos ↔ a = .B
```

## "But..."

**"The cube wasn't moving, so it has no momentum."** It wasn't moving relative to the platform. Relative to the orange portal it was moving at *v*, and it has to come out of the blue portal at that same rate or it would be squashed.

**"The piston stops when it hits the platform."** By then the whole cube is through and already moving at *v*. The piston stopping doesn't touch it. If the portal stops earlier, see [above](#what-if-the-portal-stops-partway).

**"Where does the energy come from?"** From the portal. While it passes over the cube, no force does any work on the cube, but the cube goes from no kinetic energy to *mv²*/2. In the game, the same goes for falling forever between a portal in the floor and one in the ceiling, gaining speed on every trip. If portals [bend gravity](#what-if-portals-bend-gravity), that endless fall gains nothing.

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

To make the animations again, install [pycairo](https://pycairo.readthedocs.io) and [FFmpeg](https://ffmpeg.org), then run `python3 render.py` in the `animations` folder.
