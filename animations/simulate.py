"""Simulate the cube going through the portal as one rigid body in 2D.

The trick: draw the two worlds glued together along the portal. In these "unfolded" coordinates
the portal is the line Y = 0, the orange side is below it, the blue side is above it, and the cube
is an ordinary rigid square. Gravity just points in a different direction on each side.

X runs along the portal (to the right on the orange side, down the slope on the blue side).
Y runs through it (up on the orange side, out along the blue portal's normal on the blue side).

The frame moves with the orange portal. The blue side does not notice. On the orange side a
braking portal adds an extra acceleration, and a dead stop changes all velocities at once.

Units: metres, seconds, and the mass of the cube (which cancels).
"""
import math

G = 9.81
C = S = math.sqrt(0.5)      # the blue portal is tilted by 45 degrees
MU = 0.5                    # friction of the platform, ramp and floor
K = 2.0e5                   # contact stiffness
DAMP = 500.0                # contact damping: things land with a thud, not a bounce
INERTIA = 1 / 6             # of a uniform 1 m square, per unit mass
RAMP = 1.45                 # half the length of the blue ramp
OPENING = 1.3               # half the width of the portals
DT = 2e-5


def corners(x, y, a):
    c, s = math.cos(a), math.sin(a)
    return [(x + c * u - s * w, y + s * u + c * w)
            for u, w in ((-.5, -.5), (.5, -.5), (.5, .5), (-.5, .5))]


def part_out(poly):
    """Area and centroid of the part of the polygon with Y > 0."""
    out = []
    for (x1, y1), (x2, y2) in zip(poly, poly[1:] + poly[:1]):
        if y1 > 0:
            out.append((x1, y1))
        if (y1 > 0) != (y2 > 0):
            t = y1 / (y1 - y2)
            out.append((x1 + t * (x2 - x1), 0.0))
    area = cx = cy = 0.0
    for (x1, y1), (x2, y2) in zip(out, out[1:] + out[:1]):
        k = x1 * y2 - x2 * y1
        area += k
        cx += (x1 + x2) * k
        cy += (y1 + y2) * k
    if area < 1e-12:
        return 0.0, 0.0, 0.0
    return area / 2, cx / (3 * area), cy / (3 * area)


def simulate(speed, stop_at=0.0, brake=0.0, lead=0.6, duration=3.0, sideways=True,
             sample=60):
    """`speed` of the piston; `stop_at` = height above the platform where it stops dead;
    `brake` = gradual braking, starting when the portal reaches the top of the cube.
    `sample` = frames to keep per second."""
    side = S if sideways else 0.0
    d = 1.0 + lead                       # height of the portal above the platform
    v = speed
    x, y, a = 0.0, 0.5 - d, 0.0
    vx, vy, w = 0.0, v, 0.0              # in the portal's frame the cube comes up to meet it
    frames, info = [], {}
    hopped = False
    n = int(duration / DT)
    every = round(1 / (sample * DT))
    for i in range(n):
        t = i * DT
        poly = corners(x, y, a)
        out, ox, oy = part_out(poly)
        if i % every == 0:
            frames.append(dict(t=t, x=x, y=y, a=a, d=d, v=v, out=out))
        if out > 1 - 1e-9 and 'exit' not in info:
            info['exit'] = dict(t=t, speed=vy, drift=x, tilt=math.degrees(a))

        # the piston
        braking = brake if (brake and v > 0 and d <= 1.0) else 0.0
        if braking:
            v = max(0.0, v - braking * DT)
        d -= v * DT
        if v > 0 and d <= stop_at + 1e-12 or (brake and v == 0 and not info.get('stopped')):
            # stops dead: the part still on the orange side loses the frame's speed at once, and
            # the rigid cube shares out the momentum (and spin) that is left
            inside = 1 - out
            if inside > 1e-9:
                ix = (x - out * ox) / inside
                vy -= inside * v
                w -= inside * (ix - x) * v / INERTIA
            info['stopped'] = dict(t=t, out=out, speed_after=vy)
            d, v = stop_at, 0.0

        # gravity on each part
        inside = 1 - out
        ix, iy = ((x - out * ox) / inside, (y - out * oy) / inside) if inside > 1e-9 else (x, y)
        fox, foy = out * G * side, -out * G * C
        fiy = -inside * (G + braking)
        fx, fy = fox, foy + fiy
        torque = (ox - x) * foy - (oy - y) * fox + (ix - x) * fiy

        # contacts: each is a surface point, a normal, and the surface's own speed
        touching = False
        for px, py in poly:
            rx, ry = px - x, py - y
            ux, uy = vx - w * ry, vy + w * rx
            surfaces = [(0.0, 1.0, py + d, v)]                          # the platform
            if py > 0 or d < 1e-3:                                      # the floor, blue side
                surfaces.append((-S, C, (RAMP - px) * S + py * C, 0.0))
            for nx, ny, gap, vs in surfaces:
                if gap >= 0:
                    continue
                un = ux * nx + (uy - vs) * ny
                ut = ux * ny - (uy - vs) * nx
                f = max(0.0, -K * gap - DAMP * un)
                q = -MU * f * max(-1.0, min(1.0, ut / 1e-3))
                gx, gy = f * nx + q * ny, f * ny - q * nx
                fx += gx
                fy += gy
                torque += rx * gy - ry * gx
                if nx == 0 and 'stopped' in info and not touching:
                    touching = True
                    if 'landed' not in info and hopped:
                        info['landed'] = dict(t=t, drift=x, tilt=math.degrees(a), out=out)
        if 'stopped' in info and min(py for _, py in poly) + d > 1e-3:
            hopped = True

        # the edges of the portal, which the cube can bump into while it is part of the way through
        if 1e-6 < out < 1 - 1e-6:
            for px in (-OPENING, OPENING):
                rx, ry = px - x, -y
                ca, sa = math.cos(a), math.sin(a)
                p, q = ca * rx + sa * ry, -sa * rx + ca * ry            # in the cube's own axes
                if abs(p) >= 0.5 or abs(q) >= 0.5:
                    continue
                if abs(p) > abs(q):
                    depth, bx, by = 0.5 - abs(p), -math.copysign(1, p), 0.0
                else:
                    depth, bx, by = 0.5 - abs(q), 0.0, -math.copysign(1, q)
                nx, ny = ca * bx - sa * by, sa * bx + ca * by           # pushes the cube away
                un = (vx - w * ry) * nx + (vy + w * rx) * ny
                f = max(0.0, K * depth - DAMP * un)
                fx += f * nx
                fy += f * ny
                torque += rx * f * ny - ry * f * nx

        vx += fx * DT
        vy += fy * DT
        w += torque / INERTIA * DT
        x += vx * DT
        y += vy * DT
        a += w * DT
    info['end'] = dict(drift=x, y=y, tilt=math.degrees(a), out=out, vx=vx, vy=vy, spin=w)
    return dict(frames=frames, info=info)


# `lead` is how far above the cube the portal starts, which gives a moment to see it coming
SCENES = {
    'slam': dict(speed=6.0, lead=3.6, duration=3.1),
    'stop-fast': dict(speed=10.0, stop_at=0.5, lead=5.0, duration=2.3),
    'stop-slow': dict(speed=2.0, stop_at=0.5, lead=1.2, duration=2.2),
    'stop-medium': dict(speed=4.0, stop_at=0.5, lead=2.4, duration=2.6),
    'brake': dict(speed=2.0, brake=2.0, lead=1.2, duration=3.3),
}
