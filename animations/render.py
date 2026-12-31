"""Render the simulations. Needs pycairo and ffmpeg.

    python3 render.py            all scenes, plus one video with everything
    python3 render.py slam 1.0   a single still at t = 1.0 s, for checking the layout
"""
import math
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor

import cairo

from simulate import C, OPENING, RAMP, S, SCENES, corners, part_out, simulate

W, H, PX = 1280, 720, 76            # pixels, and pixels per metre
FPS = 50
FLOOR = 0.9                         # height of the floor above the bottom of the picture
LEFT, PLATFORM = 2.6, FLOOR + 1.9   # middle and top of the platform
BLUE = (6.6, FLOOR + RAMP * S)      # middle of the blue portal
HOLD = 1.6                          # seconds to hold the last frame

TEXT = {
    'slam': ('Portal goes all the way down', '6 m/s piston', 'B: it flies out', 'exit'),
    'stop-fast': ('Portal stops dead halfway', '10 m/s piston', 'Still B: the moving half drags the rest through', 'exit'),
    'stop-slow': ('Portal stops dead halfway', '2 m/s piston', 'Neither: it hops, lands a little to the right, stays half through', 'landed'),
    'stop-medium': ('Portal stops dead halfway', '4 m/s piston', 'Neither: it hops, tips over and gets stuck in the portal', 'landed'),
    'brake': ('Portal brakes gently to a stop at the platform', '2 m/s piston, slowing at 2 m/s²', 'A: plop', 'exit'),
}
INK, GREY, RED = (.13, .13, .13), (.42, .42, .42), (.78, .16, .16)


def poly(c, pts, fill, stroke=INK, width=.03):
    c.move_to(*pts[0])
    for p in pts[1:]:
        c.line_to(*p)
    c.close_path()
    c.set_source_rgb(*fill)
    if stroke:
        c.fill_preserve()
        c.set_source_rgb(*stroke)
        c.set_line_width(width)
        c.stroke()
    else:
        c.fill()


def box(c, x1, y1, x2, y2, fill, stroke=INK):
    poly(c, [(x1, y1), (x2, y1), (x2, y2), (x1, y2)], fill, stroke)


def cube(c, f):
    """The whole cube, in unfolded coordinates."""
    c.save()
    c.translate(f['x'], f['y'])
    c.rotate(f['a'])
    box(c, -.5, -.5, .5, .5, (.82, .84, .86), None)
    box(c, -.5, .33, .5, .5, (.96, .56, .69), None)
    c.arc(0, 0, .18, 0, 2 * math.pi)
    c.set_source_rgb(1, 1, 1)
    c.fill_preserve()
    c.set_source_rgb(*INK)
    c.set_line_width(.03)
    c.stroke()
    c.rectangle(-.485, -.485, .97, .97)
    c.set_line_width(.04)
    c.stroke()
    c.restore()


def side(c, f, matrix, out):
    """Draw the part of the cube on one side of the portal."""
    c.save()
    c.transform(matrix)
    c.rectangle(-50, 0 if out else -50, 100, 50)
    c.clip()
    cube(c, f)
    c.restore()


def arrow(c, x, y, length):
    if length < .12:
        return
    c.set_source_rgb(*RED)
    c.set_line_width(.055)
    c.move_to(x, y)
    c.line_to(x, y - length + .12)
    c.stroke()
    poly(c, [(x - .11, y - length + .16), (x + .11, y - length + .16), (x, y - length)], RED, None)


def text(c, x, y, s, size, color=INK, bold=False):
    c.select_font_face('Helvetica', cairo.FONT_SLANT_NORMAL,
                       cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL)
    c.set_font_size(size)
    c.move_to(x, y)
    c.set_source_rgb(*color)
    c.show_text(s)


def draw(name, f, info, rate):
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, W, H)
    c = cairo.Context(surface)
    c.set_source_rgb(1, 1, 1)
    c.paint()
    c.save()
    c.translate(0, H)
    c.scale(PX, -PX)
    portal = PLATFORM + f['d']

    box(c, -1, -1, 20, FLOOR, (.93, .93, .93), None)
    c.move_to(-1, FLOOR), c.line_to(20, FLOOR)
    c.set_source_rgb(*GREY), c.set_line_width(.03), c.stroke()
    # platform
    box(c, LEFT - .3, FLOOR, LEFT + .3, PLATFORM, (.75, .75, .75))
    box(c, LEFT - 1.6, PLATFORM - .25, LEFT + 1.6, PLATFORM, (.3, .3, .3))
    # ramp
    bx, by = BLUE
    k = RAMP * S
    poly(c, [(bx - k, by + k), (bx + k, by - k), (bx - k, by - k)], (.85, .85, .85))

    orange = cairo.Matrix(1, 0, 0, 1, LEFT, portal)
    blue = cairo.Matrix(S, -S, S, C, bx, by)
    side(c, f, orange, False)
    # piston, with the orange portal on its underside
    box(c, LEFT - .16, portal + .3, LEFT + .16, 12, (.62, .64, .66))
    box(c, LEFT - 1.6, portal + .06, LEFT + 1.6, portal + .3, (.55, .05, .13))
    box(c, LEFT - OPENING, portal, LEFT + OPENING, portal + .1, (1, .55, 0), None)
    # blue portal
    c.save()
    c.transform(blue)
    box(c, -OPENING, -.09, OPENING, 0, (.12, .53, .9), None)
    c.restore()
    side(c, f, blue, True)

    # gravity on each part, in proportion to its mass
    square = corners(f['x'], f['y'], f['a'])
    out, ox, oy = part_out(square)
    if out > 1e-6:
        arrow(c, *blue.transform_point(ox, oy), out)
    if out < 1 - 1e-6:
        ix, iy = (f['x'] - out * ox) / (1 - out), (f['y'] - out * oy) / (1 - out)
        arrow(c, *orange.transform_point(ix, iy), 1 - out)
    c.restore()

    title, sub, verdict, when = TEXT[name]
    text(c, 420, 64, title, 34, bold=True)
    text(c, 420, 102, f'{sub}  ·  {1 / rate:g}× slow motion', 22, GREY)
    c.save()
    c.translate(428, 118), c.scale(26, -26), arrow(c, 0, 0, .85), c.restore()
    text(c, 446, 137, 'gravity on each part of the cube', 20, GREY)
    if when in info and f['t'] >= info[when]['t']:
        text(c, 420, 192, verdict, 26, (.08, .4, .75), bold=True)
    return surface


def run(name):
    spec = dict(SCENES[name])
    rate = spec.pop('rate')
    return simulate(**spec, sample=FPS / rate), rate


def video(name):
    result, rate = run(name)
    cmd = ['ffmpeg', '-y', '-loglevel', 'error', '-f', 'rawvideo', '-pix_fmt', 'bgr0',
           '-s', f'{W}x{H}', '-r', str(FPS), '-i', '-', '-c:v', 'libx264', '-crf', '18',
           '-pix_fmt', 'yuv420p', '-movflags', '+faststart', f'{name}.mp4']
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    for f in result['frames']:
        data = bytes(draw(name, f, result['info'], rate).get_data())
        p.stdin.write(data)
    for _ in range(int(HOLD * FPS)):
        p.stdin.write(data)
    p.stdin.close()
    if p.wait():
        raise SystemExit(f'ffmpeg failed on {name}')
    subprocess.run(['ffmpeg', '-y', '-loglevel', 'error', '-i', f'{name}.mp4', '-vf',
                    'fps=25,scale=800:-1:flags=lanczos,split[a][b];[a]palettegen=max_colors=64'
                    ':stats_mode=diff[p];[b][p]paletteuse=dither=none:diff_mode=rectangle',
                    f'{name}.gif'], check=True)
    return name, result['info']


if __name__ == '__main__':
    if len(sys.argv) > 2:
        name, t = sys.argv[1], float(sys.argv[2])
        result, rate = run(name)
        frame = min(result['frames'], key=lambda f: abs(f['t'] - t))
        draw(name, frame, result['info'], rate).write_to_png(sys.argv[3])
        sys.exit()
    with ProcessPoolExecutor(5) as pool:
        for name, info in pool.map(video, SCENES):
            print(name, {k: {a: round(b, 3) for a, b in v.items()} for k, v in info.items()})
    inputs = [a for n in SCENES for a in ('-i', f'{n}.mp4')]
    subprocess.run(['ffmpeg', '-y', '-loglevel', 'error', *inputs, '-filter_complex',
                    f'concat=n={len(SCENES)}:v=1', '-c:v', 'libx264', '-crf', '18', '-pix_fmt',
                    'yuv420p', '-movflags', '+faststart', 'portal-paradox.mp4'], check=True)
