#
# turtle.py: a Tkinter based turtle graphics module for Python
# Version 1.1b - 4. 5. 2009
#
# Copyright (C) 2006 - 2010  Gregor Lingl
# email: glingl@aon.at
#
# This software is provided 'as-is', without any express or implied
# warranty.  In no event will the authors be held liable for any damages
# arising from the use of this software.
#
# Permission is granted to anyone to use this software for any purpose,
# including commercial applications, and to alter it and redistribute it
# freely, subject to the following restrictions:
#
# 1. The origin of this software must not be misrepresented; you must not
#    claim that you wrote the original software. If you use this software
#    in a product, an acknowledgment in the product documentation would be
#    appreciated but is not required.
# 2. Altered source versions must be plainly marked as such, and must not be
#    misrepresented as being the original software.
# 3. This notice may not be removed or altered from any source distribution.
#
# ALTERED SOURCE VERSION: the Tkinter interface layer of the original module
# has been replaced by a Vulkan backend (SDL3 GPU API through PySDL3).
# Requires: pip install pysdl3, SDL3 + SDL3_ttf + SDL3_image, a Vulkan
# driver, and glslang or shaderc (GLSL -> SPIR-V, compiled once and cached).

"""
Imagine a robotic turtle starting at (0, 0) in the x-y plane.
After an `import turtle`, give it the command `turtle.forward(15)`, and it
moves (on-screen!) 15 pixels in the direction it is facing, drawing a line as
it moves. Give it the command `turtle.right(25)`, and it rotates in-place 25
degrees clockwise.

Turtle graphics is an implementation of the drawing tools introduced in Logo
in 1967. It was created as an educational tool, and its instant, visible
feedback makes it an effective way for learners to encounter programming
concepts. It is also a convenient way to produce simple graphical output
without bringing in external libraries.
"""

import array
import ctypes
import heapq
import itertools
import traceback
import os
import math
import time
import inspect
import sys

from os.path import isfile, split, join
from pathlib import Path
from contextlib import contextmanager
from copy import deepcopy

_tg_classes = ['ScrolledCanvas', 'TurtleScreen', 'Screen',
               'RawTurtle', 'Turtle', 'RawPen', 'Pen', 'Shape', 'Vec2D']
_tg_screen_functions = ['addshape', 'bgcolor', 'bgpic', 'bye',
        'clearscreen', 'colormode', 'delay', 'exitonclick', 'getcanvas',
        'getshapes', 'listen', 'mainloop', 'mode', 'no_animation', 'numinput',
        'onkey', 'onkeypress', 'onkeyrelease', 'onscreenclick', 'ontimer',
        'register_shape', 'resetscreen', 'screensize', 'save', 'setup',
        'setworldcoordinates', 'textinput', 'title', 'tracer', 'turtles',
        'update', 'window_height', 'window_width']
_tg_turtle_functions = ['back', 'backward', 'begin_fill', 'begin_poly', 'bk',
        'circle', 'clear', 'clearstamp', 'clearstamps', 'clone', 'color',
        'degrees', 'distance', 'dot', 'down', 'end_fill', 'end_poly', 'fd',
        'fillcolor', 'fill', 'filling', 'forward', 'get_poly', 'getpen',
        'getscreen', 'get_shapepoly', 'getturtle', 'goto', 'heading',
        'hideturtle', 'home', 'ht', 'isdown', 'isvisible', 'left', 'lt',
        'onclick', 'ondrag', 'onrelease', 'pd', 'pen', 'pencolor', 'pendown',
        'pensize', 'penup', 'poly', 'pos', 'position', 'pu', 'radians', 'right',
        'reset', 'resizemode', 'rt', 'seth', 'setheading', 'setpos',
        'setposition', 'setundobuffer', 'setx', 'sety', 'shape', 'shapesize',
        'shapetransform', 'shearfactor', 'showturtle', 'speed', 'st', 'stamp',
        'teleport', 'tilt', 'tiltangle', 'towards', 'turtlesize', 'undo',
        'undobufferentries', 'up', 'width',
        'write', 'xcor', 'ycor']
_tg_utilities = ['write_docstringdict', 'done']

__all__ = (_tg_classes + _tg_screen_functions + _tg_turtle_functions +
           _tg_utilities + ['Terminator'])

_alias_list = ['addshape', 'backward', 'bk', 'fd', 'ht', 'lt', 'pd', 'pos',
               'pu', 'rt', 'seth', 'setpos', 'setposition', 'st',
               'turtlesize', 'up', 'width']

_CFG = {"width" : 0.5,               # Screen
        "height" : 0.75,
        "canvwidth" : 400,
        "canvheight": 300,
        "leftright": None,
        "topbottom": None,
        "mode": "standard",          # TurtleScreen
        "colormode": 1.0,
        "delay": 10,
        "undobuffersize": 1000,      # RawTurtle
        "shape": "classic",
        "pencolor" : "black",
        "fillcolor" : "black",
        "resizemode" : "noresize",
        "visible" : True,
        "language": "english",        # docstrings
        "exampleturtle": "turtle",
        "examplescreen": "screen",
        "title": "Python Turtle Graphics",
        "using_IDLE": False
       }

def config_dict(filename):
    """Convert the content of a config file into a dict."""
    with open(filename, "r") as f:
        cfglines = f.readlines()
    cfgdict = {}
    for line in cfglines:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        try:
            key, value = line.split("=")
        except ValueError:
            print("Bad line in config-file %s:\n%s" % (filename,line))
            continue
        key = key.strip()
        value = value.strip()
        if value in ["True", "False", "None", "''", '""']:
            value = eval(value)
        else:
            try:
                if "." in value:
                    value = float(value)
                else:
                    value = int(value)
            except ValueError:
                pass # value need not be converted
        cfgdict[key] = value
    return cfgdict

def readconfig(cfgdict):
    """Read config files and update the configuration dict accordingly.

    If there is a turtle.cfg file in the current working directory,
    read it. If it contains an importconfig value, say 'myway',
    use the filename turtle_myway.cfg, otherwise turtle.cfg, and
    read that file from the directory where turtle.py is located.

    The configuration dict is updated first from the config file in
    the turtle.py directory, then from the one in the current working
    directory. If no config file is found, the default configuration
    is used.
    """
    default_cfg = "turtle.cfg"
    cfgdict1 = {}
    cfgdict2 = {}
    if isfile(default_cfg):
        cfgdict1 = config_dict(default_cfg)
    if "importconfig" in cfgdict1:
        default_cfg = "turtle_%s.cfg" % cfgdict1["importconfig"]
    try:
        head, tail = split(__file__)
        cfg_file2 = join(head, default_cfg)
    except Exception:
        cfg_file2 = ""
    if isfile(cfg_file2):
        cfgdict2 = config_dict(cfg_file2)
    _CFG.update(cfgdict2)
    _CFG.update(cfgdict1)

try:
    readconfig(_CFG)
except Exception:
    print ("No configfile read, reason unknown")


class Vec2D(tuple):
    """A two-dimensional vector class, used as a helper class for
    implementing turtle graphics. May be useful for turtle graphics
    programs too. Derived from tuple, so a vector is a tuple!

    Provides (for a, b vectors, k number):
       a + b: vector addition
       a - b: vector subtraction
       a * b: inner product
       k * a and a * k: multiplication with scalar
       abs(a): absolute value of a
       a.rotate(angle): rotation
    """

    def __new__(cls, x, y):
        return tuple.__new__(cls, (x, y))

    def __add__(self, other):
        return Vec2D(self[0]+other[0], self[1]+other[1])

    def __mul__(self, other):
        if isinstance(other, Vec2D):
            return self[0]*other[0]+self[1]*other[1]
        return Vec2D(self[0]*other, self[1]*other)

    def __rmul__(self, other):
        if isinstance(other, int) or isinstance(other, float):
            return Vec2D(self[0]*other, self[1]*other)
        return NotImplemented

    def __sub__(self, other):
        return Vec2D(self[0]-other[0], self[1]-other[1])

    def __neg__(self):
        return Vec2D(-self[0], -self[1])

    def __abs__(self):
        return math.hypot(*self)

    def rotate(self, angle):
        """Rotate self counterclockwise by angle."""
        perp = Vec2D(-self[1], self[0])
        angle = math.radians(angle)
        c, s = math.cos(angle), math.sin(angle)
        return Vec2D(self[0]*c+perp[0]*s, self[1]*c+perp[1]*s)

    def __getnewargs__(self):
        return (self[0], self[1])

    def __repr__(self):
        return "(%.2f,%.2f)" % self


##############################################################################
### Vulkan backend (SDL3 GPU API through PySDL3)                           ###
###                                                                        ###
### Replaces the former Tkinter interface. The canvas below imitates the   ###
### small part of tkinter.Canvas that turtle.py uses, so TurtleScreenBase  ###
### and everything above it work unchanged. All drawing is tessellated on  ###
### the CPU into one triangle list and drawn with a single Vulkan pipeline.###
###                                                                        ###
### Set TURTLE_VK_HEADLESS=1 to run without a window or GPU (used for      ###
### testing the turtle logic).                                             ###
##############################################################################

_HEADLESS = bool(os.environ.get("TURTLE_VK_HEADLESS"))


class _VkError(Exception):
    """Raised for backend failures and for drawing on a closed window.
    Plays the role tkinter.TclError played in the Tk version."""


_sdl_mod = None

def _sdl():
    """Import and initialise PySDL3 on first use."""
    global _sdl_mod
    if _sdl_mod is None:
        try:
            import sdl3
        except ImportError as e:
            raise _VkError("The Vulkan backend needs PySDL3: "
                           "pip install pysdl3") from e
        _sdl_mod = sdl3
    return _sdl_mod

def _sdlerr():
    try:
        return _sdl().SDL_GetError().decode(errors="replace")
    except Exception:
        return "unknown error"


## ---------------------------------------------------------------- colors --

_X11 = {
 "aliceblue":0xf0f8ff,"antiquewhite":0xfaebd7,"aqua":0x00ffff,
 "aquamarine":0x7fffd4,"azure":0xf0ffff,"beige":0xf5f5dc,"bisque":0xffe4c4,
 "black":0x000000,"blanchedalmond":0xffebcd,"blue":0x0000ff,
 "blueviolet":0x8a2be2,"brown":0xa52a2a,"burlywood":0xdeb887,
 "cadetblue":0x5f9ea0,"chartreuse":0x7fff00,"chocolate":0xd2691e,
 "coral":0xff7f50,"cornflowerblue":0x6495ed,"cornsilk":0xfff8dc,
 "crimson":0xdc143c,"cyan":0x00ffff,"darkblue":0x00008b,"darkcyan":0x008b8b,
 "darkgoldenrod":0xb8860b,"darkgray":0xa9a9a9,"darkgrey":0xa9a9a9,
 "darkgreen":0x006400,"darkkhaki":0xbdb76b,"darkmagenta":0x8b008b,
 "darkolivegreen":0x556b2f,"darkorange":0xff8c00,"darkorchid":0x9932cc,
 "darkred":0x8b0000,"darksalmon":0xe9967a,"darkseagreen":0x8fbc8f,
 "darkslateblue":0x483d8b,"darkslategray":0x2f4f4f,"darkslategrey":0x2f4f4f,
 "darkturquoise":0x00ced1,"darkviolet":0x9400d3,"deeppink":0xff1493,
 "deepskyblue":0x00bfff,"dimgray":0x696969,"dimgrey":0x696969,
 "dodgerblue":0x1e90ff,"firebrick":0xb22222,"floralwhite":0xfffaf0,
 "forestgreen":0x228b22,"fuchsia":0xff00ff,"gainsboro":0xdcdcdc,
 "ghostwhite":0xf8f8ff,"gold":0xffd700,"goldenrod":0xdaa520,
 # X11 (Tk) values differ from CSS for these four:
 "gray":0xbebebe,"grey":0xbebebe,"green":0x00ff00,"maroon":0xb03060,
 "purple":0xa020f0,
 "greenyellow":0xadff2f,"honeydew":0xf0fff0,"hotpink":0xff69b4,
 "indianred":0xcd5c5c,"indigo":0x4b0082,"ivory":0xfffff0,"khaki":0xf0e68c,
 "lavender":0xe6e6fa,"lavenderblush":0xfff0f5,"lawngreen":0x7cfc00,
 "lemonchiffon":0xfffacd,"lightblue":0xadd8e6,"lightcoral":0xf08080,
 "lightcyan":0xe0ffff,"lightgoldenrod":0xeedd82,
 "lightgoldenrodyellow":0xfafad2,"lightgray":0xd3d3d3,"lightgrey":0xd3d3d3,
 "lightgreen":0x90ee90,"lightpink":0xffb6c1,"lightsalmon":0xffa07a,
 "lightseagreen":0x20b2aa,"lightskyblue":0x87cefa,"lightslateblue":0x8470ff,
 "lightslategray":0x778899,"lightslategrey":0x778899,
 "lightsteelblue":0xb0c4de,"lightyellow":0xffffe0,"lime":0x00ff00,
 "limegreen":0x32cd32,"linen":0xfaf0e6,"magenta":0xff00ff,
 "mediumaquamarine":0x66cdaa,"mediumblue":0x0000cd,"mediumorchid":0xba55d3,
 "mediumpurple":0x9370db,"mediumseagreen":0x3cb371,
 "mediumslateblue":0x7b68ee,"mediumspringgreen":0x00fa9a,
 "mediumturquoise":0x48d1cc,"mediumvioletred":0xc71585,
 "midnightblue":0x191970,"mintcream":0xf5fffa,"mistyrose":0xffe4e1,
 "moccasin":0xffe4b5,"navajowhite":0xffdead,"navy":0x000080,
 "navyblue":0x000080,"oldlace":0xfdf5e6,"olive":0x808000,
 "olivedrab":0x6b8e23,"orange":0xffa500,"orangered":0xff4500,
 "orchid":0xda70d6,"palegoldenrod":0xeee8aa,"palegreen":0x98fb98,
 "paleturquoise":0xafeeee,"palevioletred":0xdb7093,"papayawhip":0xffefd5,
 "peachpuff":0xffdab9,"peru":0xcd853f,"pink":0xffc0cb,"plum":0xdda0dd,
 "powderblue":0xb0e0e6,"red":0xff0000,"rosybrown":0xbc8f8f,
 "royalblue":0x4169e1,"saddlebrown":0x8b4513,"salmon":0xfa8072,
 "sandybrown":0xf4a460,"seagreen":0x2e8b57,"seashell":0xfff5ee,
 "sienna":0xa0522d,"silver":0xc0c0c0,"skyblue":0x87ceeb,
 "slateblue":0x6a5acd,"slategray":0x708090,"slategrey":0x708090,
 "snow":0xfffafa,"springgreen":0x00ff7f,"steelblue":0x4682b4,"tan":0xd2b48c,
 "teal":0x008080,"thistle":0xd8bfd8,"tomato":0xff6347,"turquoise":0x40e0d0,
 "violet":0xee82ee,"violetred":0xd02090,"wheat":0xf5deb3,"white":0xffffff,
 "whitesmoke":0xf5f5f5,"yellow":0xffff00,"yellowgreen":0x9acd32,
}
# Tk/X11 numbered shades ("red3", "SkyBlue4") are approximated by darkening.
_SHADE = {"1": 1.0, "2": 0.932, "3": 0.804, "4": 0.545}
_color_cache = {}

def _parse_color(spec):
    """Return (r, g, b, a) floats in 0..1 for a Tk-style color string,
    or None if spec is not a legal color."""
    if not isinstance(spec, str):
        return None
    try:
        return _color_cache[spec]
    except KeyError:
        pass
    s = spec.strip().lower().replace(" ", "")
    rgb = None
    if s.startswith("#"):
        h = s[1:]
        if h and len(h) % 3 == 0 and len(h) <= 12:
            try:
                n = len(h) // 3
                mx = float(16 ** n - 1)
                rgb = tuple(int(h[i*n:(i+1)*n], 16) / mx for i in range(3))
            except ValueError:
                rgb = None
    else:
        v = _X11.get(s)
        if v is not None:
            rgb = ((v >> 16) / 255.0, ((v >> 8) & 255) / 255.0, (v & 255) / 255.0)
        elif s[:4] in ("gray", "grey") and s[4:].isdigit() and int(s[4:]) <= 100:
            g = int(s[4:]) / 100.0
            rgb = (g, g, g)
        elif s and s[-1] in _SHADE and s[:-1] in _X11:
            v = _X11[s[:-1]]
            f = _SHADE[s[-1]]
            rgb = (f * (v >> 16) / 255.0, f * ((v >> 8) & 255) / 255.0,
                   f * (v & 255) / 255.0)
    res = None if rgb is None else (rgb[0], rgb[1], rgb[2], 1.0)
    _color_cache[spec] = res
    return res


## -------------------------------------------------------------- geometry --

_unit_circles = {}

def _unit_circle(n):
    c = _unit_circles.get(n)
    if c is None:
        c = [(math.cos(2*math.pi*i/n), math.sin(2*math.pi*i/n))
             for i in range(n + 1)]
        _unit_circles[n] = c
    return c

def _vert(out, x, y, u, v, c):
    out.extend((x, y, u, v, c[0], c[1], c[2], c[3]))

def _tess_line(out, pts, width, c, closed=False):
    """Append triangles for a polyline with round joins and caps."""
    if closed and len(pts) > 2:
        pts = list(pts) + [pts[0]]
    hw = max(width, 1.0) / 2.0
    segs = len(pts) - 1
    for i in range(segs):
        x0, y0 = pts[i]
        x1, y1 = pts[i + 1]
        dx, dy = x1 - x0, y1 - y0
        ln = math.hypot(dx, dy)
        if ln < 1e-9:
            continue
        nx, ny = -dy / ln * hw, dx / ln * hw
        a = (x0 + nx, y0 + ny); b = (x0 - nx, y0 - ny)
        cc = (x1 - nx, y1 - ny); d = (x1 + nx, y1 + ny)
        for p in (a, b, cc, a, cc, d):
            _vert(out, p[0], p[1], 0.0, 0.0, c)
    if hw >= 1.0:       # round joins/caps (skipped for hairlines)
        n = 8 if hw < 2 else min(40, int(hw * 3) + 8)
        circ = _unit_circle(n)
        for (x, y) in pts:
            for k in range(n):
                _vert(out, x, y, 0.0, 0.0, c)
                _vert(out, x + circ[k][0]*hw, y + circ[k][1]*hw, 0.0, 0.0, c)
                _vert(out, x + circ[k+1][0]*hw, y + circ[k+1][1]*hw, 0.0, 0.0, c)

def _is_convex(pts):
    n = len(pts)
    sign = 0
    total = 0.0
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        x2, y2 = pts[(i + 2) % n]
        ax, ay, bx, by = x1 - x0, y1 - y0, x2 - x1, y2 - y1
        cr = ax * by - ay * bx
        if abs(cr) > 1e-12:
            s = 1 if cr > 0 else -1
            if sign and s != sign:
                return False
            sign = s
        total += math.atan2(cr, ax * bx + ay * by)
    return abs(abs(total) - 2 * math.pi) < 1e-6

def _evenodd_triangles(pts):
    """Triangulate a polygon with the even-odd rule (like Tk) by
    slicing it into horizontal trapezoids."""
    n = len(pts)
    edges = []
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        if y0 == y1:
            continue
        if y0 > y1:
            x0, y0, x1, y1 = x1, y1, x0, y0
        edges.append((y0, y1, x0, x1))          # ymin, ymax, x@ymin, x@ymax
    edges.sort()
    ys = {p[1] for p in pts}
    for i in range(len(edges)):
        ay0, ay1, ax0, ax1 = edges[i]
        for j in range(i + 1, len(edges)):
            by0, by1, bx0, bx1 = edges[j]
            if by0 >= ay1:
                break
            # intersection of the two segments
            d1x, d1y = ax1 - ax0, ay1 - ay0
            d2x, d2y = bx1 - bx0, by1 - by0
            den = d1x * d2y - d1y * d2x
            if abs(den) < 1e-12:
                continue
            t = ((bx0 - ax0) * d2y - (by0 - ay0) * d2x) / den
            u = ((bx0 - ax0) * d1y - (by0 - ay0) * d1x) / den
            if 1e-9 < t < 1 - 1e-9 and 1e-9 < u < 1 - 1e-9:
                ys.add(ay0 + t * d1y)
    ys = sorted(ys)
    tris = []
    for k in range(len(ys) - 1):
        ya, yb = ys[k], ys[k + 1]
        if yb - ya < 1e-9:
            continue
        ym = (ya + yb) / 2.0
        xs = []
        for (y0, y1, x0, x1) in edges:
            if y0 < ym < y1:
                f = (x1 - x0) / (y1 - y0)
                xs.append((x0 + (ym - y0) * f, x0 + (ya - y0) * f,
                           x0 + (yb - y0) * f))
        xs.sort()
        for m in range(0, len(xs) - 1, 2):
            _, la, lb = xs[m]
            _, ra, rb = xs[m + 1]
            tris.extend(((la, ya), (ra, ya), (lb, yb),
                         (ra, ya), (rb, yb), (lb, yb)))
    return tris

def _tess_fill(out, pts, c):
    n = len(pts)
    if n < 3:
        return
    if _is_convex(pts):
        x0, y0 = pts[0]
        for i in range(1, n - 1):
            for (x, y) in (pts[0], pts[i], pts[i + 1]):
                _vert(out, x, y, 0.0, 0.0, c)
    else:
        for (x, y) in _evenodd_triangles(pts):
            _vert(out, x, y, 0.0, 0.0, c)

def _point_in_poly(x, y, pts):
    inside = False
    n = len(pts)
    j = n - 1
    for i in range(n):
        xi, yi = pts[i]
        xj, yj = pts[j]
        if (yi > y) != (yj > y) and x < (xj - xi) * (y - yi) / (yj - yi) + xi:
            inside = not inside
        j = i
    return inside

def _dist_seg(px, py, x0, y0, x1, y1):
    dx, dy = x1 - x0, y1 - y0
    l2 = dx * dx + dy * dy
    t = 0.0 if l2 == 0 else max(0.0, min(1.0, ((px-x0)*dx + (py-y0)*dy) / l2))
    return math.hypot(px - (x0 + t*dx), py - (y0 + t*dy))


## ---------------------------------------------------- fonts / pictures --

_font_cache = {}
_ttf_ready = False

def _ttf():
    global _ttf_ready
    sdl = _sdl()
    if not _ttf_ready:
        if not sdl.TTF_Init():
            raise _VkError("SDL_ttf init failed: " + _sdlerr())
        _ttf_ready = True
    return sdl

def _font_file(family, bold, italic):
    import subprocess, shutil
    pattern = family or "sans"
    if bold:
        pattern += ":bold"
    if italic:
        pattern += ":italic"
    fc = shutil.which("fc-match")
    if fc:
        try:
            r = subprocess.run([fc, "-f", "%{file}", pattern],
                               capture_output=True, text=True, timeout=5)
            if r.returncode == 0 and r.stdout and isfile(r.stdout):
                return r.stdout
        except Exception:
            pass
    for p in ("/usr/share/fonts/TTF/DejaVuSans.ttf",
              "/usr/share/fonts/dejavu/DejaVuSans.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
              "/usr/share/fonts/noto/NotoSans-Regular.ttf"):
        if isfile(p):
            return p
    raise _VkError("No usable font found (install fontconfig and a font)")

def _parse_font(font):
    """Tk-style font -> (family, pixel size, bold, italic, underline, strike)."""
    if isinstance(font, str):
        font = tuple(font.split())
    family, size, style = "sans", 12, ""
    try:
        family = font[0]
        size = int(font[1]) if len(font) > 1 else 12
        style = " ".join(font[2:]) if len(font) > 2 else ""
    except (TypeError, ValueError, IndexError):
        pass
    px = -size if size < 0 else max(1, round(size * 96 / 72))
    st = style.lower()
    return (family, px, "bold" in st, "italic" in st,
            "underline" in st, "overstrike" in st)

def _load_font(font):
    key = _parse_font(font)
    f = _font_cache.get(key)
    if f is None:
        sdl = _ttf()
        family, px, bold, italic, ul, ov = key
        f = sdl.TTF_OpenFont(_font_file(family, bold, italic).encode(),
                             float(px))
        if not f:
            raise _VkError("Cannot open font: " + _sdlerr())
        flags = 0
        if bold: flags |= sdl.TTF_STYLE_BOLD
        if italic: flags |= sdl.TTF_STYLE_ITALIC
        if ul: flags |= sdl.TTF_STYLE_UNDERLINE
        if ov: flags |= sdl.TTF_STYLE_STRIKETHROUGH
        sdl.TTF_SetFontStyle(f, flags)
        _font_cache[key] = f
    return f

def _text_size(text, font):
    """Pixel size (w, h) of text rendered with font."""
    if _HEADLESS:
        size = _parse_font(font)[1]
        lines = text.split("\n")
        return (int(max(len(l) for l in lines) * size * 0.6) + 1,
                int(len(lines) * size * 1.2) + 1)
    sdl = _ttf()
    w, h = ctypes.c_int(0), ctypes.c_int(0)
    data = text.encode()
    if not sdl.TTF_GetStringSizeWrapped(_load_font(font), data, 0, 0,
                                        ctypes.byref(w), ctypes.byref(h)):
        raise _VkError("TTF_GetStringSizeWrapped: " + _sdlerr())
    return max(w.value, 1), max(h.value, 1)

def _surface_rgba(surf):
    """Copy an SDL_Surface into tightly packed RGBA bytes; frees surf."""
    sdl = _sdl()
    conv = sdl.SDL_ConvertSurface(surf, sdl.SDL_PIXELFORMAT_RGBA32)
    sdl.SDL_DestroySurface(surf)
    if not conv:
        raise _VkError("SDL_ConvertSurface: " + _sdlerr())
    s = conv.contents
    w, h, pitch = s.w, s.h, s.pitch
    raw = ctypes.string_at(s.pixels, pitch * h)
    sdl.SDL_DestroySurface(conv)
    if pitch != w * 4:
        raw = b"".join(raw[y*pitch:y*pitch + w*4] for y in range(h))
    return w, h, raw

def _render_text_rgba(text, font):
    sdl = _ttf()
    white = sdl.SDL_Color(255, 255, 255, 255)
    surf = sdl.TTF_RenderText_Blended_Wrapped(_load_font(font), text.encode(),
                                              0, white, 0)
    if not surf:
        raise _VkError("TTF_RenderText_Blended_Wrapped: " + _sdlerr())
    return _surface_rgba(surf)


class _VkImage:
    """Replacement for tkinter.PhotoImage: RGBA pixels in system memory,
    uploaded to the GPU the first time they are drawn."""

    def __init__(self, w, h, rgba):
        self._w, self._h, self.rgba = w, h, rgba

    def width(self):
        return self._w

    def height(self):
        return self._h

    @classmethod
    def blank(cls):
        return cls(1, 1, b"\x00\x00\x00\x00")

    @classmethod
    def from_file(cls, filename):
        if not isfile(filename):
            raise _VkError('image file "%s" doesn\'t exist' % filename)
        if _HEADLESS:
            return cls.blank()
        sdl = _sdl()
        surf = sdl.IMG_Load(str(filename).encode())
        if not surf:
            surf = sdl.SDL_LoadBMP(str(filename).encode())
        if not surf:
            raise _VkError("cannot load image %s: %s" % (filename, _sdlerr()))
        w, h, raw = _surface_rgba(surf)
        return cls(w, h, raw)


## ------------------------------------------------------------ GPU side --

_VERT_GLSL = """#version 450
layout(location=0) in vec2 inPos;
layout(location=1) in vec2 inUV;
layout(location=2) in vec4 inColor;
layout(location=0) out vec2 vUV;
layout(location=1) out vec4 vColor;
layout(set=1, binding=0) uniform Viewport { vec4 vp; };
void main() {
    vUV = inUV;
    vColor = inColor;
    // canvas units (origin centre, y down) -> clip space (y up)
    gl_Position = vec4(inPos.x / vp.x * 2.0, -inPos.y / vp.y * 2.0, 0.0, 1.0);
}
"""

_FRAG_GLSL = """#version 450
layout(location=0) in vec2 vUV;
layout(location=1) in vec4 vColor;
layout(location=0) out vec4 outColor;
layout(set=2, binding=0) uniform sampler2D tex;
void main() { outColor = texture(tex, vUV) * vColor; }
"""

def _compile_glsl(src, stage):
    """GLSL -> SPIR-V with glslangValidator or glslc; cached on disk."""
    import hashlib, subprocess, shutil, tempfile
    from pathlib import Path
    cache = Path(os.environ.get("XDG_CACHE_HOME",
                                Path.home() / ".cache")) / "turtle_vk"
    out = cache / ("%s.%s.spv" % (
        hashlib.sha1((stage + src).encode()).hexdigest()[:16], stage))
    if out.exists():
        return out.read_bytes()
    cache.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        srcfile = Path(td) / ("shader." + stage)
        srcfile.write_text(src)
        tmp = Path(td) / "out.spv"
        if shutil.which("glslangValidator"):
            cmd = ["glslangValidator", "-V", str(srcfile), "-o", str(tmp)]
        elif shutil.which("glslc"):
            cmd = ["glslc", "-fshader-stage=" + ("vertex" if stage == "vert"
                   else "fragment"), str(srcfile), "-o", str(tmp)]
        else:
            raise _VkError("No GLSL compiler found. Install one "
                           "(Arch: pacman -S glslang  or  pacman -S shaderc).")
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            raise _VkError("Shader compile failed:\n" + r.stdout + r.stderr)
        data = tmp.read_bytes()
    out.write_bytes(data)
    return data


class _Gpu:
    """Owns the Vulkan device (through SDL_GPU), pipeline and buffers."""

    VERTEX_PITCH = 32          # x y u v r g b a, all float32

    def __init__(self, window):
        s = self.s = _sdl()
        self.window = window
        self.dev = s.SDL_CreateGPUDevice(s.SDL_GPU_SHADERFORMAT_SPIRV,
                                         False, b"vulkan")
        if not self.dev:
            raise _VkError("Could not create a Vulkan device: " + _sdlerr())
        if not s.SDL_ClaimWindowForGPUDevice(self.dev, window):
            raise _VkError("Could not claim window: " + _sdlerr())
        mode = s.SDL_GPU_PRESENTMODE_VSYNC
        want = os.environ.get("TURTLE_VK_PRESENT", "mailbox").lower()
        for name, const in (("immediate", s.SDL_GPU_PRESENTMODE_IMMEDIATE),
                            ("mailbox", s.SDL_GPU_PRESENTMODE_MAILBOX)):
            if want == name and s.SDL_WindowSupportsGPUPresentMode(
                    self.dev, window, const):
                mode = const
        s.SDL_SetGPUSwapchainParameters(
            self.dev, window, s.SDL_GPU_SWAPCHAINCOMPOSITION_SDR, mode)
        self.vs = self._shader(_VERT_GLSL, "vert", s.SDL_GPU_SHADERSTAGE_VERTEX,
                               0, 1)
        self.fs = self._shader(_FRAG_GLSL, "frag",
                               s.SDL_GPU_SHADERSTAGE_FRAGMENT, 1, 0)
        self.pipeline = self._make_pipeline()
        self.sampler = self._make_sampler()
        self.vbuf = self.vtb = None
        self.vcap = 0
        self._textures = {}          # key -> (gpu texture, w, h)
        self._pending = []           # (texture, w, h, rgba) awaiting upload
        self.white = self._new_texture(1, 1, b"\xff\xff\xff\xff")

    # -- setup helpers
    def _shader(self, src, stage, sdlstage, nsamplers, nubos):
        s = self.s
        spv = _compile_glsl(src, stage)
        buf = ctypes.create_string_buffer(spv, len(spv))
        info = s.SDL_GPUShaderCreateInfo()
        info.code_size = len(spv)
        info.code = ctypes.cast(buf, ctypes.POINTER(ctypes.c_uint8))
        info.entrypoint = b"main"
        info.format = s.SDL_GPU_SHADERFORMAT_SPIRV
        info.stage = sdlstage
        info.num_samplers = nsamplers
        info.num_uniform_buffers = nubos
        sh = s.SDL_CreateGPUShader(self.dev, ctypes.byref(info))
        if not sh:
            raise _VkError("SDL_CreateGPUShader: " + _sdlerr())
        return sh

    def _make_pipeline(self):
        s = self.s
        vb = s.SDL_GPUVertexBufferDescription()
        vb.slot = 0
        vb.pitch = self.VERTEX_PITCH
        vb.input_rate = s.SDL_GPU_VERTEXINPUTRATE_VERTEX
        attrs = (s.SDL_GPUVertexAttribute * 3)()
        for i, (fmt, off) in enumerate(
                ((s.SDL_GPU_VERTEXELEMENTFORMAT_FLOAT2, 0),
                 (s.SDL_GPU_VERTEXELEMENTFORMAT_FLOAT2, 8),
                 (s.SDL_GPU_VERTEXELEMENTFORMAT_FLOAT4, 16))):
            attrs[i].location = i
            attrs[i].buffer_slot = 0
            attrs[i].format = fmt
            attrs[i].offset = off
        ct = s.SDL_GPUColorTargetDescription()
        ct.format = s.SDL_GetGPUSwapchainTextureFormat(self.dev, self.window)
        bs = ct.blend_state
        bs.enable_blend = True
        bs.src_color_blendfactor = s.SDL_GPU_BLENDFACTOR_SRC_ALPHA
        bs.dst_color_blendfactor = s.SDL_GPU_BLENDFACTOR_ONE_MINUS_SRC_ALPHA
        bs.color_blend_op = s.SDL_GPU_BLENDOP_ADD
        bs.src_alpha_blendfactor = s.SDL_GPU_BLENDFACTOR_ONE
        bs.dst_alpha_blendfactor = s.SDL_GPU_BLENDFACTOR_ONE_MINUS_SRC_ALPHA
        bs.alpha_blend_op = s.SDL_GPU_BLENDOP_ADD
        pi = s.SDL_GPUGraphicsPipelineCreateInfo()
        pi.vertex_shader = self.vs
        pi.fragment_shader = self.fs
        pi.vertex_input_state.vertex_buffer_descriptions = ctypes.pointer(vb)
        pi.vertex_input_state.num_vertex_buffers = 1
        pi.vertex_input_state.vertex_attributes = ctypes.cast(
            attrs, ctypes.POINTER(s.SDL_GPUVertexAttribute))
        pi.vertex_input_state.num_vertex_attributes = 3
        pi.primitive_type = s.SDL_GPU_PRIMITIVETYPE_TRIANGLELIST
        pi.rasterizer_state.fill_mode = s.SDL_GPU_FILLMODE_FILL
        pi.rasterizer_state.cull_mode = s.SDL_GPU_CULLMODE_NONE
        pi.rasterizer_state.front_face = s.SDL_GPU_FRONTFACE_COUNTER_CLOCKWISE
        pi.multisample_state.sample_count = s.SDL_GPU_SAMPLECOUNT_1
        pi.target_info.color_target_descriptions = ctypes.pointer(ct)
        pi.target_info.num_color_targets = 1
        pipe = s.SDL_CreateGPUGraphicsPipeline(self.dev, ctypes.byref(pi))
        if not pipe:
            raise _VkError("SDL_CreateGPUGraphicsPipeline: " + _sdlerr())
        return pipe

    def _make_sampler(self):
        s = self.s
        si = s.SDL_GPUSamplerCreateInfo()
        si.min_filter = si.mag_filter = s.SDL_GPU_FILTER_LINEAR
        si.mipmap_mode = s.SDL_GPU_SAMPLERMIPMAPMODE_NEAREST
        si.address_mode_u = si.address_mode_v = si.address_mode_w = \
            s.SDL_GPU_SAMPLERADDRESSMODE_CLAMP_TO_EDGE
        smp = s.SDL_CreateGPUSampler(self.dev, ctypes.byref(si))
        if not smp:
            raise _VkError("SDL_CreateGPUSampler: " + _sdlerr())
        return smp

    # -- textures
    def _new_texture(self, w, h, rgba):
        s = self.s
        ti = s.SDL_GPUTextureCreateInfo()
        ti.type = s.SDL_GPU_TEXTURETYPE_2D
        ti.format = s.SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM
        ti.usage = s.SDL_GPU_TEXTUREUSAGE_SAMPLER
        ti.width, ti.height = w, h
        ti.layer_count_or_depth = 1
        ti.num_levels = 1
        ti.sample_count = s.SDL_GPU_SAMPLECOUNT_1
        tex = s.SDL_CreateGPUTexture(self.dev, ctypes.byref(ti))
        if not tex:
            raise _VkError("SDL_CreateGPUTexture: " + _sdlerr())
        self._pending.append((tex, w, h, rgba))
        return tex

    def texture(self, key):
        """GPU texture for a batch key (None = plain white)."""
        if key is None:
            return self.white
        ent = self._textures.get(key)
        if ent is None:
            if key[0] == "img":
                im = key[1]
                tex = self._new_texture(im.width(), im.height(), im.rgba)
            else:
                w, h, raw = _render_text_rgba(key[1], key[2])
                tex = self._new_texture(w, h, raw)
            ent = self._textures[key] = tex
            if len(self._textures) > 400:        # drop the oldest entries
                for old in list(self._textures)[:100]:
                    if old[0] == "txt":
                        self.s.SDL_ReleaseGPUTexture(
                            self.dev, self._textures.pop(old))
        return ent

    def text_size(self, text, font):
        return _text_size(text, font)

    # -- one frame
    def _ensure_vbuf(self, nbytes):
        s = self.s
        if nbytes <= self.vcap:
            return
        cap = max(65536, 1 << (nbytes - 1).bit_length())
        if self.vbuf:
            s.SDL_ReleaseGPUBuffer(self.dev, self.vbuf)
            s.SDL_ReleaseGPUTransferBuffer(self.dev, self.vtb)
        bi = s.SDL_GPUBufferCreateInfo()
        bi.usage = s.SDL_GPU_BUFFERUSAGE_VERTEX
        bi.size = cap
        self.vbuf = s.SDL_CreateGPUBuffer(self.dev, ctypes.byref(bi))
        ti = s.SDL_GPUTransferBufferCreateInfo()
        ti.usage = s.SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD
        ti.size = cap
        self.vtb = s.SDL_CreateGPUTransferBuffer(self.dev, ctypes.byref(ti))
        if not self.vbuf or not self.vtb:
            raise _VkError("vertex buffer allocation failed: " + _sdlerr())
        self.vcap = cap

    def render(self, batches, vdata, bg, width, height):
        s = self.s
        dev = self.dev
        nbytes = len(vdata)
        if nbytes:
            self._ensure_vbuf(nbytes)
        # resolve textures first so their uploads are queued
        resolved = [(self.texture(k), first, cnt) for k, first, cnt in batches]
        cmd = s.SDL_AcquireGPUCommandBuffer(dev)
        if not cmd:
            raise _VkError("SDL_AcquireGPUCommandBuffer: " + _sdlerr())

        pending, self._pending = self._pending, []
        if pending or nbytes:
            tex_bytes = sum(len(p[3]) for p in pending)
            ti = s.SDL_GPUTransferBufferCreateInfo()
            ti.usage = s.SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD
            ti.size = max(tex_bytes, 1)
            ttb = s.SDL_CreateGPUTransferBuffer(dev, ctypes.byref(ti))
            if pending:
                ptr = s.SDL_MapGPUTransferBuffer(dev, ttb, False)
                off = 0
                for (_, _, _, raw) in pending:
                    ctypes.memmove(ptr + off, raw, len(raw))
                    off += len(raw)
                s.SDL_UnmapGPUTransferBuffer(dev, ttb)
            if nbytes:
                ptr = s.SDL_MapGPUTransferBuffer(dev, self.vtb, True)
                ctypes.memmove(ptr, vdata, nbytes)
                s.SDL_UnmapGPUTransferBuffer(dev, self.vtb)
            cp = s.SDL_BeginGPUCopyPass(cmd)
            off = 0
            for (tex, w, h, raw) in pending:
                src = s.SDL_GPUTextureTransferInfo()
                src.transfer_buffer = ttb
                src.offset = off
                src.pixels_per_row = w
                src.rows_per_layer = h
                dst = s.SDL_GPUTextureRegion()
                dst.texture = tex
                dst.w, dst.h, dst.d = w, h, 1
                s.SDL_UploadToGPUTexture(cp, ctypes.byref(src),
                                         ctypes.byref(dst), False)
                off += len(raw)
            if nbytes:
                src = s.SDL_GPUTransferBufferLocation()
                src.transfer_buffer = self.vtb
                src.offset = 0
                dst = s.SDL_GPUBufferRegion()
                dst.buffer = self.vbuf
                dst.offset = 0
                dst.size = nbytes
                s.SDL_UploadToGPUBuffer(cp, ctypes.byref(src),
                                        ctypes.byref(dst), True)
            s.SDL_EndGPUCopyPass(cp)
            s.SDL_ReleaseGPUTransferBuffer(dev, ttb)

        swap = ctypes.POINTER(s.SDL_GPUTexture)()
        sw, sh = ctypes.c_uint32(0), ctypes.c_uint32(0)
        ok = s.SDL_WaitAndAcquireGPUSwapchainTexture(
            cmd, self.window, ctypes.byref(swap), ctypes.byref(sw),
            ctypes.byref(sh))
        if ok and swap:
            tgt = s.SDL_GPUColorTargetInfo()
            tgt.texture = swap
            tgt.clear_color = s.SDL_FColor(bg[0], bg[1], bg[2], 1.0)
            tgt.load_op = s.SDL_GPU_LOADOP_CLEAR
            tgt.store_op = s.SDL_GPU_STOREOP_STORE
            rp = s.SDL_BeginGPURenderPass(cmd, ctypes.byref(tgt), 1, None)
            if nbytes:
                s.SDL_BindGPUGraphicsPipeline(rp, self.pipeline)
                vbind = s.SDL_GPUBufferBinding()
                vbind.buffer = self.vbuf
                vbind.offset = 0
                s.SDL_BindGPUVertexBuffers(rp, 0, ctypes.byref(vbind), 1)
                uni = (ctypes.c_float * 4)(float(width), float(height), 0, 0)
                s.SDL_PushGPUVertexUniformData(cmd, 0, ctypes.byref(uni), 16)
                for (tex, first, cnt) in resolved:
                    sb = s.SDL_GPUTextureSamplerBinding()
                    sb.texture = tex
                    sb.sampler = self.sampler
                    s.SDL_BindGPUFragmentSamplers(rp, 0, ctypes.byref(sb), 1)
                    s.SDL_DrawGPUPrimitives(rp, cnt, 1, first, 0)
            s.SDL_EndGPURenderPass(rp)
        s.SDL_SubmitGPUCommandBuffer(cmd)

    def close(self):
        s = self.s
        s.SDL_WaitForGPUIdle(self.dev)
        for tex in list(self._textures.values()) + [self.white]:
            s.SDL_ReleaseGPUTexture(self.dev, tex)
        for (tex, _, _, _) in self._pending:
            if tex != self.white:
                s.SDL_ReleaseGPUTexture(self.dev, tex)
        if self.vbuf:
            s.SDL_ReleaseGPUBuffer(self.dev, self.vbuf)
            s.SDL_ReleaseGPUTransferBuffer(self.dev, self.vtb)
        s.SDL_ReleaseGPUSampler(self.dev, self.sampler)
        s.SDL_ReleaseGPUGraphicsPipeline(self.dev, self.pipeline)
        s.SDL_ReleaseGPUShader(self.dev, self.vs)
        s.SDL_ReleaseGPUShader(self.dev, self.fs)
        s.SDL_ReleaseWindowFromGPUDevice(self.dev, self.window)
        s.SDL_DestroyGPUDevice(self.dev)


class _NullGpu:
    """Stand-in used when TURTLE_VK_HEADLESS is set: no drawing at all."""
    white = None
    def texture(self, key):
        return key
    def text_size(self, text, font):
        return _text_size(text, font)
    def render(self, batches, vdata, bg, width, height):
        pass
    def close(self):
        pass


## ----------------------------------------------------------------- keys --

_KEYSYMS = {13: "Return", 27: "Escape", 8: "BackSpace", 9: "Tab",
            127: "Delete", 32: "space",
            ord(","): "comma", ord("."): "period", ord("/"): "slash",
            ord(";"): "semicolon", ord("'"): "apostrophe",
            ord("["): "bracketleft", ord("]"): "bracketright",
            ord("\\"): "backslash", ord("-"): "minus", ord("="): "equal",
            ord("`"): "grave"}
_KEYNAMES = {"Up": "Up", "Down": "Down", "Left": "Left", "Right": "Right",
             "Home": "Home", "End": "End", "Page Up": "Prior",
             "Page Down": "Next", "Insert": "Insert",
             "Left Shift": "Shift_L", "Right Shift": "Shift_R",
             "Left Ctrl": "Control_L", "Right Ctrl": "Control_R",
             "Left Alt": "Alt_L", "Right Alt": "Alt_R",
             "Keypad Enter": "KP_Enter"}

def _keysym(keycode, shift):
    """Translate an SDL keycode into the Tk keysym turtle's onkey expects."""
    if keycode in _KEYSYMS:
        return _KEYSYMS[keycode]
    if 33 <= keycode < 127:
        ch = chr(keycode)
        return ch.upper() if (shift and ch.isalpha()) else ch
    name = _sdl().SDL_GetKeyName(keycode).decode(errors="replace")
    return _KEYNAMES.get(name, name.replace(" ", "_"))


## --------------------------------------------------------------- canvas --

class _Event:
    def __init__(self, x, y):
        self.x, self.y = x, y

class _Item:
    __slots__ = ("kind", "coords", "fill", "outline", "width", "image",
                 "text", "anchor", "font", "cache")
    def __init__(self, kind):
        self.kind = kind
        self.coords = []
        self.fill = ""
        self.outline = ""
        self.width = 1.0
        self.image = None
        self.text = ""
        self.anchor = "center"
        self.font = ("Arial", 8, "normal")
        self.cache = None

    def points(self):
        c = self.coords
        return [(c[i], c[i + 1]) for i in range(0, len(c) - 1, 2)]


class _VkCanvas:
    """The slice of tkinter.Canvas that turtle.py needs, drawn with Vulkan.

    Canvas coordinates: origin at the centre of the window, y pointing down
    (same as Tk once turtle.py applies its scrollregion)."""

    def __init__(self, root, width, height, canvwidth, canvheight):
        self._root = root
        self.canvwidth = canvwidth
        self.canvheight = canvheight
        self._w, self._h = int(width), int(height)
        self._items = {}
        self._order = []
        self._next = 1
        self._bg = "white"
        self._ibind = {}              # (item, sequence) -> [functions]
        self._cbind = {}              # sequence -> [functions]
        self._timers = []             # heap of (due, seq, fun)
        self._tseq = itertools.count()
        self._down = set()            # mouse buttons currently held
        self._grab = {}               # button -> item pressed on
        self._dirty = True
        self._closed = False

    # -- state
    def _check(self):
        if self._closed:
            raise _VkError("the turtle window has been closed")

    def _touch(self, it=None):
        if it is not None:
            it.cache = None
        self._dirty = True

    def config(self, **kw):
        if "bg" in kw:
            self._bg = kw["bg"]
            self._dirty = True
        # scrollregion etc. are accepted and ignored

    configure = config

    def cget(self, key):
        if key == "bg":
            return self._bg
        if key == "width":
            return self._w
        if key == "height":
            return self._h
        raise _VkError("unknown option -%s" % key)

    __getitem__ = cget

    def reset(self, canvwidth=None, canvheight=None, bg=None):
        if canvwidth is not None:
            self.canvwidth = canvwidth
        if canvheight is not None:
            self.canvheight = canvheight
        if bg is not None:
            self._bg = bg
        self._dirty = True

    def winfo_width(self):
        return self._w

    def winfo_height(self):
        return self._h

    def _set_size(self, w, h):
        self._w, self._h = max(1, int(w)), max(1, int(h))
        self._dirty = True

    def canvasx(self, x):
        return x - self._w / 2.0

    def canvasy(self, y):
        return y - self._h / 2.0

    # -- items
    def _new(self, kind, coords, **kw):
        self._check()
        it = _Item(kind)
        iid = self._next
        self._next += 1
        self._items[iid] = it
        self._order.append(iid)
        self._setcoords(it, coords)
        self._configure(it, kw)
        self._dirty = True
        return iid

    @staticmethod
    def _flat(args):
        if len(args) == 1 and not isinstance(args[0], (int, float)):
            args = tuple(args[0])
        if args and isinstance(args[0], (tuple, list)):
            args = tuple(v for p in args for v in p)
        return [float(v) for v in args]

    def _setcoords(self, it, coords):
        it.coords = self._flat(tuple(coords))
        it.cache = None

    def _configure(self, it, kw):
        for k, v in kw.items():
            if k in ("fill", "outline", "anchor", "font", "text"):
                setattr(it, k, v)
            elif k == "width":
                it.width = float(v)
            elif k == "image":
                it.image = v if isinstance(v, _VkImage) else None
            # capstyle, joinstyle, ... are accepted and ignored
        it.cache = None

    def create_polygon(self, *coords, **kw):
        return self._new("polygon", coords, **kw)

    def create_line(self, *coords, **kw):
        return self._new("line", coords, **kw)

    def create_text(self, x, y, **kw):
        return self._new("text", (x, y), **kw)

    def create_image(self, x, y, **kw):
        return self._new("image", (x, y), **kw)

    def coords(self, item, *args):
        self._check()
        it = self._items[item]
        if not args:
            return list(it.coords)
        self._setcoords(it, args)
        self._dirty = True

    def itemconfigure(self, item, **kw):
        self._check()
        self._configure(self._items[item], kw)
        self._dirty = True

    itemconfig = itemconfigure

    def delete(self, item):
        self._check()
        if item == "all":
            self._items.clear()
            self._order.clear()
            self._ibind.clear()
        elif item in self._items:
            del self._items[item]
            self._order.remove(item)
            for key in [k for k in self._ibind if k[0] == item]:
                del self._ibind[key]
        self._dirty = True

    def tag_raise(self, item):
        if item in self._items:
            self._order.remove(item)
            self._order.append(item)
            self._dirty = True

    def tag_lower(self, item):
        if item in self._items:
            self._order.remove(item)
            self._order.insert(0, item)
            self._dirty = True

    def find_all(self):
        return tuple(self._order)

    def type(self, item):
        return self._items[item].kind

    def _text_box(self, it):
        x, y = it.coords[0], it.coords[1]
        w, h = _text_size(it.text, it.font) if it.text else (0, 0)
        a = it.anchor
        left = x - w if "e" in a else (x if "w" in a else x - w / 2.0)
        top = y - h if "s" in a else (y if "n" in a else y - h / 2.0)
        return left, top, w, h

    def bbox(self, item):
        it = self._items[item]
        if it.kind == "text":
            l, t, w, h = self._text_box(it)
            return (int(l), int(t), int(l + w), int(t + h))
        if it.kind == "image" and it.image is not None:
            x, y = it.coords[0], it.coords[1]
            w, h = it.image.width(), it.image.height()
            return (x - w / 2, y - h / 2, x + w / 2, y + h / 2)
        pts = it.points()
        if not pts:
            return None
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        return (min(xs), min(ys), max(xs), max(ys))

    def postscript(self, *a, **kw):
        raise NotImplementedError(
            "PostScript export is not available with the Vulkan backend")

    # -- tessellation
    def _tessellate(self, it, gpu):
        """Return [(batch key, array of vertices)] for one item."""
        parts = []
        if it.kind in ("polygon", "line"):
            pts = it.points()
            out = array.array("f")
            if it.kind == "polygon":
                f = _parse_color(it.fill) if it.fill else None
                o = _parse_color(it.outline) if it.outline else None
                if f and len(pts) >= 3:
                    _tess_fill(out, pts, f)
                if o and len(pts) >= 2:
                    _tess_line(out, pts, it.width, o, closed=True)
            else:
                c = _parse_color(it.fill) if it.fill else None
                if c and len(pts) >= 2:
                    _tess_line(out, pts, it.width, c)
            parts.append((None, out))
        elif it.kind == "image":
            im = it.image
            if im is not None and len(it.coords) >= 2:
                x, y = it.coords[0], it.coords[1]
                hw, hh = im.width() / 2.0, im.height() / 2.0
                out = array.array("f")
                white = (1.0, 1.0, 1.0, 1.0)
                for (px, py, u, v) in ((x-hw, y-hh, 0, 0), (x+hw, y-hh, 1, 0),
                                       (x-hw, y+hh, 0, 1), (x+hw, y-hh, 1, 0),
                                       (x+hw, y+hh, 1, 1), (x-hw, y+hh, 0, 1)):
                    _vert(out, px, py, u, v, white)
                parts.append((("img", im), out))
        elif it.kind == "text":
            c = _parse_color(it.fill) if it.fill else (0.0, 0.0, 0.0, 1.0)
            if it.text and c:
                l, t, w, h = self._text_box(it)
                out = array.array("f")
                for (px, py, u, v) in ((l, t, 0, 0), (l+w, t, 1, 0),
                                       (l, t+h, 0, 1), (l+w, t, 1, 0),
                                       (l+w, t+h, 1, 1), (l, t+h, 0, 1)):
                    _vert(out, px, py, u, v, c)
                key = ("txt", it.text, tuple(it.font) if not isinstance(
                    it.font, str) else it.font)
                parts.append((key, out))
        return parts

    def _build_frame(self, gpu):
        batches = []
        out = array.array("f")
        count = 0
        for iid in self._order:
            it = self._items[iid]
            if it.cache is None:
                it.cache = self._tessellate(it, gpu)
            for key, arr in it.cache:
                n = len(arr) // 8
                if not n:
                    continue
                if batches and batches[-1][0] == key:
                    batches[-1][2] += n
                else:
                    batches.append([key, count, n])
                count += n
                out.extend(arr)
        return batches, out.tobytes()

    def render(self):
        self._check()
        root = self._root
        batches, vdata = self._build_frame(root.gpu)
        bg = _parse_color(self._bg) or (1.0, 1.0, 1.0, 1.0)
        root.gpu.render(batches, vdata, bg, self._w, self._h)
        self._dirty = False

    # -- hit testing and event dispatch
    def _hit(self, it, x, y):
        pts = it.points()
        if it.kind == "polygon":
            if it.fill and len(pts) >= 3 and _point_in_poly(x, y, pts):
                return True
            if it.outline and len(pts) >= 2:
                lim = max(it.width, 1.0) / 2.0 + 1
                for i in range(len(pts)):
                    a, b = pts[i], pts[(i + 1) % len(pts)]
                    if _dist_seg(x, y, a[0], a[1], b[0], b[1]) <= lim:
                        return True
            return False
        if it.kind == "line":
            if not it.fill:
                return False
            lim = max(it.width, 1.0) / 2.0 + 1
            return any(_dist_seg(x, y, pts[i][0], pts[i][1],
                                 pts[i+1][0], pts[i+1][1]) <= lim
                       for i in range(len(pts) - 1))
        if it.kind == "image" and it.image is not None:
            cx, cy = it.coords[0], it.coords[1]
            return (abs(x - cx) <= it.image.width() / 2.0 and
                    abs(y - cy) <= it.image.height() / 2.0)
        if it.kind == "text" and it.text:
            l, t, w, h = self._text_box(it)
            return l <= x <= l + w and t <= y <= t + h
        return False

    def _item_at(self, x, y):
        for iid in reversed(self._order):
            if self._hit(self._items[iid], x, y):
                return iid
        return None

    def tag_bind(self, item, sequence, func, add=None):
        lst = self._ibind.setdefault((item, sequence), [])
        if not add:
            del lst[:]
        lst.append(func)

    def tag_unbind(self, item, sequence, funcid=None):
        self._ibind.pop((item, sequence), None)

    def bind(self, sequence, func, add=None):
        lst = self._cbind.setdefault(sequence, [])
        if not add:
            del lst[:]
        lst.append(func)

    def unbind(self, sequence, funcid=None):
        self._cbind.pop(sequence, None)

    def _run(self, funcs, event):
        for f in list(funcs):
            try:
                f(event)
            except Terminator:
                raise
            except Exception:
                traceback.print_exc()

    def _dispatch_mouse(self, kind, button, x, y):
        ev = _Event(x, y)
        cx, cy = self.canvasx(x), self.canvasy(y)
        if kind == "press":
            self._down.add(button)
            item = self._item_at(cx, cy)
            self._grab[button] = item
            seq = "<Button-%d>" % button
            if item is not None:
                self._run(self._ibind.get((item, seq), ()), ev)
            self._run(self._cbind.get(seq, ()), ev)
        elif kind == "release":
            self._down.discard(button)
            item = self._grab.pop(button, None)
            seq = "<Button%d-ButtonRelease>" % button
            if item is not None:
                self._run(self._ibind.get((item, seq), ()), ev)
            self._run(self._cbind.get(seq, ()), ev)
        else:                                            # motion
            for b in sorted(self._down):
                seq = "<Button%d-Motion>" % b
                item = self._grab.get(b)
                if item is not None:
                    self._run(self._ibind.get((item, seq), ()), ev)
                self._run(self._cbind.get(seq, ()), ev)

    def _dispatch_key(self, down, keysym):
        base = "<KeyPress" if down else "<KeyRelease"
        ev = _Event(0, 0)
        self._run(self._cbind.get(base + "-" + keysym + ">", ()), ev)
        self._run(self._cbind.get(base + ">", ()), ev)

    # -- timers / loop
    def after(self, ms, fun=None):
        if fun is None:                 # Tk semantics: plain sleep
            if ms > 0:
                time.sleep(ms / 1000.0)
            return None
        heapq.heappush(self._timers, (time.monotonic() + ms / 1000.0,
                                      next(self._tseq), fun))

    def after_idle(self, fun):
        self.after(0, fun)

    def _run_timers(self):
        now = time.monotonic()
        while self._timers and self._timers[0][0] <= now:
            _, _, fun = heapq.heappop(self._timers)
            try:
                fun()
            except Terminator:
                raise
            except Exception:
                traceback.print_exc()

    def _next_timeout(self):
        if not self._timers:
            return None
        return max(0.0, self._timers[0][0] - time.monotonic())

    def _pump(self, timeout=0.0):
        """Handle pending window-system events; wait up to timeout seconds
        for the first one."""
        root = self._root
        if root._win is None:
            return
        sdl = _sdl()
        ev = sdl.SDL_Event()
        got = False
        if timeout > 0:
            got = sdl.SDL_WaitEventTimeout(ctypes.byref(ev),
                                           int(timeout * 1000) + 1)
        while got or sdl.SDL_PollEvent(ctypes.byref(ev)):
            got = False
            t = ev.type
            if t in (sdl.SDL_EVENT_QUIT, sdl.SDL_EVENT_WINDOW_CLOSE_REQUESTED):
                root._request_close()
                return
            if t in (sdl.SDL_EVENT_WINDOW_RESIZED,
                     sdl.SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED,
                     sdl.SDL_EVENT_WINDOW_EXPOSED):
                w, h = ctypes.c_int(0), ctypes.c_int(0)
                sdl.SDL_GetWindowSize(root._win, ctypes.byref(w),
                                      ctypes.byref(h))
                self._set_size(w.value, h.value)
            elif t == sdl.SDL_EVENT_MOUSE_BUTTON_DOWN:
                self._dispatch_mouse("press", ev.button.button,
                                     ev.button.x, ev.button.y)
            elif t == sdl.SDL_EVENT_MOUSE_BUTTON_UP:
                self._dispatch_mouse("release", ev.button.button,
                                     ev.button.x, ev.button.y)
            elif t == sdl.SDL_EVENT_MOUSE_MOTION:
                self._dispatch_mouse("motion", 0, ev.motion.x, ev.motion.y)
            elif t in (sdl.SDL_EVENT_KEY_DOWN, sdl.SDL_EVENT_KEY_UP):
                shift = bool(ev.key.mod & sdl.SDL_KMOD_SHIFT)
                self._dispatch_key(t == sdl.SDL_EVENT_KEY_DOWN,
                                   _keysym(ev.key.key, shift))
            if self._closed:
                return

    def update_idletasks(self):
        self._check()
        if self._dirty:
            self.render()

    def update(self):
        self._check()
        self._pump(0.0)
        if self._closed:
            return
        self._run_timers()
        if self._dirty and not self._closed:
            self.render()

    def focus_force(self):
        win = self._root._win
        if win is not None:
            _sdl().SDL_RaiseWindow(win)

    def mainloop(self):
        self._root._show()
        while not self._closed:
            if self._dirty:
                self.render()
            wait = self._next_timeout()
            if wait is None:
                wait = 0.25
            if self._root._win is None:          # headless: nothing to wait on
                if not self._timers:
                    break
                time.sleep(wait)
            else:
                self._pump(min(wait, 0.25))
            if self._closed:
                break
            self._run_timers()

    def _shutdown(self):
        self._closed = True


# Names the rest of turtle.py (and user programs) know.
ScrolledCanvas = Canvas = _VkCanvas


class _Root:
    """The native window. Plays the role _Root(tkinter.Tk) played."""

    def __init__(self):
        self._closed = False
        self._destroy_cb = None
        self._shown = False
        self._canvas = None
        self._win = None
        self.gpu = None
        self._title = _CFG["title"]
        self._size = (640, 480)
        if _HEADLESS:
            return
        sdl = _sdl()
        if not sdl.SDL_Init(sdl.SDL_INIT_VIDEO):
            raise _VkError("SDL_Init failed: " + _sdlerr())
        flags = (sdl.SDL_WINDOW_RESIZABLE | sdl.SDL_WINDOW_HIDDEN |
                 sdl.SDL_WINDOW_HIGH_PIXEL_DENSITY)
        self._win = sdl.SDL_CreateWindow(self._title.encode(), 640, 480, flags)
        if not self._win:
            raise _VkError("SDL_CreateWindow failed: " + _sdlerr())

    def title(self, text):
        self._title = text
        if self._win is not None:
            _sdl().SDL_SetWindowTitle(self._win, text.encode())

    def setupcanvas(self, width, height, cwidth, cheight):
        sw, sh = self.win_width(), self.win_height()
        w = sw * width if isinstance(width, float) and 0 <= width <= 1 else width
        h = sh * height if isinstance(height, float) and 0 <= height <= 1 else height
        self._canvas = _VkCanvas(self, w, h, cwidth, cheight)
        if self._win is None:
            self.gpu = _NullGpu()
        else:
            self.gpu = _Gpu(self._win)

    def _getcanvas(self):
        return self._canvas

    def set_geometry(self, width, height, startx, starty):
        width, height = int(width), int(height)
        if self._win is not None:
            sdl = _sdl()
            sdl.SDL_SetWindowSize(self._win, width, height)
            sdl.SDL_SetWindowPosition(self._win, int(startx), int(starty))
        self._canvas._set_size(width, height)
        self._show()

    def _show(self):
        if self._win is not None and not self._shown:
            _sdl().SDL_ShowWindow(self._win)
        self._shown = True

    def ondestroy(self, destroy):
        self._destroy_cb = destroy

    def _request_close(self):
        if self._destroy_cb is not None:
            self._destroy_cb()
        else:
            self.destroy()

    def win_width(self):
        return self._display()[0]

    def win_height(self):
        return self._display()[1]

    def _display(self):
        if self._win is None:
            return 1920, 1080
        sdl = _sdl()
        mode = sdl.SDL_GetCurrentDisplayMode(sdl.SDL_GetPrimaryDisplay())
        if mode:
            return mode.contents.w, mode.contents.h
        return 1280, 800

    def destroy(self):
        if self._closed:
            return
        self._closed = True
        if self._canvas is not None:
            self._canvas._shutdown()
        if self.gpu is not None:
            self.gpu.close()
        if self._win is not None:
            sdl = _sdl()
            sdl.SDL_DestroyWindow(self._win)
            self._win = None
            sdl.SDL_QuitSubSystem(sdl.SDL_INIT_VIDEO)


class TurtleScreenBase:
    """Provide the basic graphics functionality.
       Interface between the Vulkan canvas and turtle.py.

       To port turtle.py to some different graphics toolkit
       a corresponding TurtleScreenBase class has to be implemented.
    """

    def _blankimage(self):
        """Return a blank image object."""
        return _VkImage.blank()

    def _image(self, filename):
        """Return an image object containing the
        imagedata from an image file named filename.
        """
        return _VkImage.from_file(filename)

    def __init__(self, cv):
        self.cv = cv
        w = self.cv.canvwidth
        h = self.cv.canvheight
        self.canvwidth = w
        self.canvheight = h
        self.xscale = self.yscale = 1.0
        self._updating = False

    def _createpoly(self):
        """Create an invisible polygon item on canvas self.cv."""
        return self.cv.create_polygon((0, 0, 0, 0, 0, 0), fill="", outline="")

    def _drawpoly(self, polyitem, coordlist, fill=None,
                  outline=None, width=None, top=False):
        """Configure polygon item polyitem according to the given arguments.

        Arguments:
            coordlist -- a sequence of coordinates
            fill -- the fill color
            outline -- the outline color
            width -- the outline width
            top -- a boolean value, which specifies if polyitem will be
                put on top of the canvas' display list so it will not
                be covered by other items
        """
        cl = []
        for x, y in coordlist:
            cl.append(x * self.xscale)
            cl.append(-y * self.yscale)
        self.cv.coords(polyitem, *cl)
        if fill is not None:
            self.cv.itemconfigure(polyitem, fill=fill)
        if outline is not None:
            self.cv.itemconfigure(polyitem, outline=outline)
        if width is not None:
            self.cv.itemconfigure(polyitem, width=width)
        if top:
            self.cv.tag_raise(polyitem)

    def _createline(self):
        """Create an invisible line item on canvas self.cv."""
        return self.cv.create_line(0, 0, 0, 0, fill="", width=2)

    def _drawline(self, lineitem, coordlist=None,
                  fill=None, width=None, top=False):
        """Configure line item lineitem according to the given arguments.

        Arguments:
            coordlist -- a sequence of coordinates
            fill -- the drawing color
            width -- the width of the drawn line
            top -- a boolean value, which specifies if lineitem will be
                put on top of the canvas' display list so it will not
                be covered by other items
        """
        if coordlist is not None:
            cl = []
            for x, y in coordlist:
                cl.append(x * self.xscale)
                cl.append(-y * self.yscale)
            self.cv.coords(lineitem, *cl)
        if fill is not None:
            self.cv.itemconfigure(lineitem, fill=fill)
        if width is not None:
            self.cv.itemconfigure(lineitem, width=width)
        if top:
            self.cv.tag_raise(lineitem)

    def _delete(self, item):
        """Delete graphics item from canvas.

        If item is "all", delete all graphics items.
        """
        self.cv.delete(item)

    def _update(self):
        """Redraw graphics items on canvas."""
        if self._updating:
            # Reentrant call (e.g. a drag handler moving the turtle):
            # flush drawing without reprocessing input.
            self.cv.update_idletasks()
            return
        self._updating = True
        try:
            self.cv.update()
        finally:
            self._updating = False

    def _delay(self, delay):
        """Delay subsequent canvas actions for delay ms."""
        self.cv.after(delay)

    def _iscolorstring(self, color):
        """Check if the string color is a legal color string."""
        return _parse_color(color) is not None

    def _bgcolor(self, color=None):
        """Set canvas' backgroundcolor if color is not None,
        else return backgroundcolor."""
        if color is not None:
            self.cv.config(bg = color)
            self._update()
        else:
            return self.cv.cget("bg")

    def _write(self, pos, txt, align, font, pencolor):
        """Write txt at pos on the canvas with specified font and color.

        Return text item and x-coord of right bottom corner of text's
        bounding box.
        """
        x, y = pos
        x = x * self.xscale
        y = y * self.yscale
        anchor = {"left":"sw", "center":"s", "right":"se" }
        item = self.cv.create_text(x-1, -y, text = txt, anchor = anchor[align],
                                        fill = pencolor, font = font)
        x0, y0, x1, y1 = self.cv.bbox(item)
        return item, x1-1

    def _onclick(self, item, fun, num=1, add=None):
        """Bind fun to mouse-click event on turtle.
        fun must be a function with two arguments, the coordinates
        of the clicked point on the canvas.
        num, the number of the mouse-button defaults to 1
        """
        if fun is None:
            self.cv.tag_unbind(item, "<Button-%s>" % num)
        else:
            def eventfun(event):
                x, y = (self.cv.canvasx(event.x)/self.xscale,
                        -self.cv.canvasy(event.y)/self.yscale)
                fun(x, y)
            self.cv.tag_bind(item, "<Button-%s>" % num, eventfun, add)

    def _onrelease(self, item, fun, num=1, add=None):
        """Bind fun to mouse-button-release event on turtle.
        fun must be a function with two arguments, the coordinates
        of the point on the canvas where mouse button is released.
        num, the number of the mouse-button defaults to 1

        If a turtle is clicked, first _onclick-event will be performed,
        then _onscreensclick-event.
        """
        if fun is None:
            self.cv.tag_unbind(item, "<Button%s-ButtonRelease>" % num)
        else:
            def eventfun(event):
                x, y = (self.cv.canvasx(event.x)/self.xscale,
                        -self.cv.canvasy(event.y)/self.yscale)
                fun(x, y)
            self.cv.tag_bind(item, "<Button%s-ButtonRelease>" % num,
                             eventfun, add)

    def _ondrag(self, item, fun, num=1, add=None):
        """Bind fun to mouse-move-event (with pressed mouse button) on turtle.
        fun must be a function with two arguments, the coordinates of the
        actual mouse position on the canvas.
        num, the number of the mouse-button defaults to 1

        Every sequence of mouse-move-events on a turtle is preceded by a
        mouse-click event on that turtle.
        """
        if fun is None:
            self.cv.tag_unbind(item, "<Button%s-Motion>" % num)
        else:
            def eventfun(event):
                try:
                    x, y = (self.cv.canvasx(event.x)/self.xscale,
                           -self.cv.canvasy(event.y)/self.yscale)
                    fun(x, y)
                except Exception:
                    pass
            self.cv.tag_bind(item, "<Button%s-Motion>" % num, eventfun, add)

    def _onscreenclick(self, fun, num=1, add=None):
        """Bind fun to mouse-click event on canvas.
        fun must be a function with two arguments, the coordinates
        of the clicked point on the canvas.
        num, the number of the mouse-button defaults to 1

        If a turtle is clicked, first _onclick-event will be performed,
        then _onscreensclick-event.
        """
        if fun is None:
            self.cv.unbind("<Button-%s>" % num)
        else:
            def eventfun(event):
                x, y = (self.cv.canvasx(event.x)/self.xscale,
                        -self.cv.canvasy(event.y)/self.yscale)
                fun(x, y)
            self.cv.bind("<Button-%s>" % num, eventfun, add)

    def _onkeyrelease(self, fun, key):
        """Bind fun to key-release event of key.
        Canvas must have focus. See method listen
        """
        if fun is None:
            self.cv.unbind("<KeyRelease-%s>" % key, None)
        else:
            def eventfun(event):
                fun()
            self.cv.bind("<KeyRelease-%s>" % key, eventfun)

    def _onkeypress(self, fun, key=None):
        """If key is given, bind fun to key-press event of key.
        Otherwise bind fun to any key-press.
        Canvas must have focus. See method listen.
        """
        if fun is None:
            if key is None:
                self.cv.unbind("<KeyPress>", None)
            else:
                self.cv.unbind("<KeyPress-%s>" % key, None)
        else:
            def eventfun(event):
                fun()
            if key is None:
                self.cv.bind("<KeyPress>", eventfun)
            else:
                self.cv.bind("<KeyPress-%s>" % key, eventfun)

    def _listen(self):
        """Set focus on canvas (in order to collect key-events)
        """
        self.cv.focus_force()

    def _ontimer(self, fun, t):
        """Install a timer, which calls fun after t milliseconds.
        """
        if t == 0:
            self.cv.after_idle(fun)
        else:
            self.cv.after(t, fun)

    def _createimage(self, image):
        """Create and return image item on canvas.
        """
        return self.cv.create_image(0, 0, image=image)

    def _drawimage(self, item, pos, image):
        """Configure image item as to draw image object
        at position (x,y) on canvas)
        """
        x, y = pos
        self.cv.coords(item, (x * self.xscale, -y * self.yscale))
        self.cv.itemconfig(item, image=image)

    def _setbgpic(self, item, image):
        """Configure image item as to draw image object
        at center of canvas. Set item to the first item
        in the displaylist, so it will be drawn below
        any other item ."""
        self.cv.itemconfig(item, image=image)
        self.cv.tag_lower(item)

    def _type(self, item):
        """Return 'line' or 'polygon' or 'image' depending on
        type of item.
        """
        return self.cv.type(item)

    def _pointlist(self, item):
        """Return list of coordinate pairs of points of item.

        For example:
            >>> getscreen()._pointlist(getturtle().turtle._item)
            [(0.0, 9.9999999999999982), (0.0, -9.9999999999999982),
            (9.9999999999999982, 0.0)]
        """
        cl = self.cv.coords(item)
        pl = [(cl[i], -cl[i+1]) for i in range(0, len(cl), 2)]
        return  pl

    def _setscrollregion(self, srx1, sry1, srx2, sry2):
        self.cv.config(scrollregion=(srx1, sry1, srx2, sry2))

    def _rescale(self, xscalefactor, yscalefactor):
        for item in self.cv.find_all():
            coordinates = list(self.cv.coords(item))
            newcoordlist = []
            while coordinates:
                x, y = coordinates[:2]
                newcoordlist.append(x * xscalefactor)
                newcoordlist.append(y * yscalefactor)
                coordinates = coordinates[2:]
            self.cv.coords(item, *newcoordlist)

    def _resize(self, canvwidth=None, canvheight=None, bg=None):
        """Resize the canvas the turtles are drawing on.

        Does not alter the drawing window.
        """
        if canvwidth is canvheight is bg is None:
            return self.cv.canvwidth, self.cv.canvheight
        if canvwidth is not None:
            self.canvwidth = canvwidth
        if canvheight is not None:
            self.canvheight = canvheight
        self.cv.reset(canvwidth, canvheight, bg)

    def _window_size(self):
        """Return the width and height of the turtle window."""
        return self.cv.winfo_width(), self.cv.winfo_height()

    def mainloop(self):
        """Start the event loop.

        Must be the last statement in a turtle graphics program. Returns
        when the turtle window is closed.
        """
        self.cv.mainloop()

    def _dialog(self, kind, title, prompt, **kw):
        """Ask for a value: a Tk dialog if tkinter works here, else the
        terminal. (The Vulkan window has no widget toolkit of its own.)"""
        try:
            import tkinter
            from tkinter import simpledialog
            root = tkinter.Tk()
            root.withdraw()
        except Exception:
            root = None
        if root is not None:
            try:
                if kind == "str":
                    return simpledialog.askstring(title, prompt, parent=root)
                return simpledialog.askfloat(title, prompt, parent=root, **kw)
            finally:
                root.destroy()
        while True:
            try:
                raw = input("%s: %s " % (title, prompt))
            except EOFError:
                return None
            if kind == "str":
                return raw
            if raw == "":
                return kw.get("initialvalue")
            try:
                val = float(raw)
            except ValueError:
                print("Not a number.")
                continue
            lo, hi = kw.get("minvalue"), kw.get("maxvalue")
            if (lo is not None and val < lo) or (hi is not None and val > hi):
                print("Out of range.")
                continue
            return val

    def textinput(self, title, prompt):
        """Pop up a dialog window for input of a string.

        title is the title of the dialog window and prompt is a text
        describing what information to input. Return the string entered.
        If the dialog is canceled, return None.

        Arguments:
            title -- a string
            prompt -- a string

        Example (for a TurtleScreen instance named screen):
            >>> screen.textinput("NIM", "Name of first player:")
        """
        return self._dialog("str", title, prompt)

    def numinput(self, title, prompt, default=None, minval=None, maxval=None):
        """Pop up a dialog window for input of a number.

        title is the title of the dialog window and prompt is a text
        describing what numerical information to input. default is the
        default value, minval and maxval are the minimum and maximum
        values for input. If these are given, the number entered must be
        between minval and maxval. If not, a hint is issued and the dialog
        remains open for correction. Return the number entered.
        If the dialog is canceled, return None.

        Arguments:
            title -- a string
            prompt -- a string
            default -- a number or None
            minval -- a number or None
            maxval -- a number or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.numinput("Poker", "Your stakes:", 1000,
            ...                 minval=10, maxval=10000)
        """
        return self._dialog("num", title, prompt, initialvalue=default,
                            minvalue=minval, maxvalue=maxval)


##############################################################################
###                  End of Vulkan interface                               ###
##############################################################################


class Terminator(Exception):
    """Will be raised in TurtleScreen.update, if _RUNNING becomes False.

    This stops execution of a turtle graphics script.
    Main purpose: use in the Demo-Viewer turtle.Demo.py.
    """
    pass


class TurtleGraphicsError(Exception):
    """Raised for invalid arguments or operations."""


class Shape:
    """Data structure modeling shapes.

    type_ is one of the strings "polygon", "image" or "compound". What
    data must be depends on type_: for "polygon" a tuple of pairs of
    coordinates, for "image" an image (only used internally), and for
    "compound" None, as a compound shape is built up using the
    addcomponent method.
    """
    def __init__(self, type_, data=None):
        self._type = type_
        if type_ == "polygon":
            if isinstance(data, list):
                data = tuple(data)
        elif type_ == "image":
            assert(isinstance(data, _VkImage))
        elif type_ == "compound":
            data = []
        else:
            raise TurtleGraphicsError("There is no shape type %s" % type_)
        self._data = data

    def addcomponent(self, poly, fill, outline=None):
        """Add a component to a shape of type "compound".

        poly is a polygon, a tuple of pairs of numbers. fill is the color
        the polygon is filled with and outline is the color of its
        outline. If outline is not given, fill is used for it as well.

        Arguments:
            poly -- a tuple of pairs of numbers
            fill -- a color
            outline -- a color or None

        Example:
            >>> poly = ((0,0), (10,-5), (0,10), (-10,-5))
            >>> s = Shape("compound")
            >>> s.addcomponent(poly, "red", "blue")
            >>> # ... add more components and then use register_shape()
        """
        if self._type != "compound":
            raise TurtleGraphicsError("Cannot add component to %s Shape"
                                                                % self._type)
        if outline is None:
            outline = fill
        self._data.append([poly, fill, outline])


class Tbuffer:
    """Ring buffer used as undo buffer for RawTurtle objects."""

    def __init__(self, bufsize=10):
        self.bufsize = bufsize
        self.buffer = [[None]] * bufsize
        self.ptr = -1
        self.cumulate = False

    def reset(self, bufsize=None):
        if bufsize is None:
            for i in range(self.bufsize):
                self.buffer[i] = [None]
        else:
            self.bufsize = bufsize
            self.buffer = [[None]] * bufsize
        self.ptr = -1

    def push(self, item):
        if self.bufsize > 0:
            if not self.cumulate:
                self.ptr = (self.ptr + 1) % self.bufsize
                self.buffer[self.ptr] = item
            else:
                self.buffer[self.ptr].append(item)

    def pop(self):
        if self.bufsize > 0:
            item = self.buffer[self.ptr]
            if item is None:
                return None
            else:
                self.buffer[self.ptr] = [None]
                self.ptr = (self.ptr - 1) % self.bufsize
                return (item)

    def remove(self, item):
        if item not in self.buffer:
            return
        index = self.buffer.index(item)
        self.buffer.remove(item)
        if index <= self.ptr:
            self.ptr = (self.ptr - 1) % self.bufsize
        self.buffer.insert((self.ptr+1) % self.bufsize, [None])

    def nr_of_items(self):
        return self.bufsize - self.buffer.count([None])

    def __repr__(self):
        return str(self.buffer) + " " + str(self.ptr)



class TurtleScreen(TurtleScreenBase):
    """Provides screen oriented methods like bgcolor etc.

    Only relies upon the methods of TurtleScreenBase and not upon
    components of the underlying graphics toolkit, which is Tkinter
    in this case.
    """
    _RUNNING = True

    def __init__(self, cv, mode=_CFG["mode"],
                 colormode=_CFG["colormode"], delay=_CFG["delay"]):
        TurtleScreenBase.__init__(self, cv)

        self._shapes = {
                   "arrow" : Shape("polygon", ((-10,0), (10,0), (0,10))),
                  "turtle" : Shape("polygon", ((0,16), (-2,14), (-1,10), (-4,7),
                              (-7,9), (-9,8), (-6,5), (-7,1), (-5,-3), (-8,-6),
                              (-6,-8), (-4,-5), (0,-7), (4,-5), (6,-8), (8,-6),
                              (5,-3), (7,1), (6,5), (9,8), (7,9), (4,7), (1,10),
                              (2,14))),
                  "circle" : Shape("polygon", ((10,0), (9.51,3.09), (8.09,5.88),
                              (5.88,8.09), (3.09,9.51), (0,10), (-3.09,9.51),
                              (-5.88,8.09), (-8.09,5.88), (-9.51,3.09), (-10,0),
                              (-9.51,-3.09), (-8.09,-5.88), (-5.88,-8.09),
                              (-3.09,-9.51), (-0.00,-10.00), (3.09,-9.51),
                              (5.88,-8.09), (8.09,-5.88), (9.51,-3.09))),
                  "square" : Shape("polygon", ((10,-10), (10,10), (-10,10),
                              (-10,-10))),
                "triangle" : Shape("polygon", ((10,-5.77), (0,11.55),
                              (-10,-5.77))),
                  "classic": Shape("polygon", ((0,0),(-5,-9),(0,-7),(5,-9))),
                   "blank" : Shape("image", self._blankimage())
                  }

        self._bgpics = {"nopic" : ""}

        self._mode = mode
        self._delayvalue = delay
        self._colormode = _CFG["colormode"]
        self._keys = []
        self.clear()
        # A new screen means that turtle graphics is running again.
        TurtleScreen._RUNNING = True

    def clear(self):
        """Delete all drawings and all turtles from the TurtleScreen.

        Aliases: clear | clearscreen

        Reset the now empty TurtleScreen to its initial state: white
        background, no background image, no event bindings and tracing on.
        As a function, this method is only available under the name
        clearscreen. The function clear is derived from the Turtle method
        clear.

        Example (for a TurtleScreen instance named screen):
            >>> screen.clearscreen()
        """
        self._delayvalue = _CFG["delay"]
        self._colormode = _CFG["colormode"]
        self._delete("all")
        self._bgpic = self._createimage("")
        self._bgpicname = "nopic"
        self._tracing = 1
        self._updatecounter = 0
        self._turtles = []
        self.bgcolor("white")
        for btn in 1, 2, 3:
            self.onclick(None, btn)
        self.onkeypress(None)
        for key in self._keys[:]:
            self.onkey(None, key)
            self.onkeypress(None, key)
        Turtle._pen = None

    def mode(self, mode=None):
        """Set the turtle mode and perform a reset.

        mode is one of the strings "standard", "logo" or "world". If mode
        is not given, return the current mode.

        Mode "standard" is compatible with the old turtle module. Mode
        "logo" is compatible with most Logo turtle graphics. Mode "world"
        uses user-defined world coordinates, see setworldcoordinates(). In
        this mode, angles appear distorted if the x and y units are not of
        equal length.

             Mode      Initial turtle heading     positive angles
         ------------|-------------------------|-------------------
          "standard"    to the right (east)       counterclockwise
            "logo"        upward    (north)         clockwise

        Argument:
            mode -- a string or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.mode("logo")  # resets turtle heading to north
            >>> screen.mode()
            'logo'
        """
        if mode is None:
            return self._mode
        mode = mode.lower()
        if mode not in ["standard", "logo", "world"]:
            raise TurtleGraphicsError("No turtle-graphics-mode %s" % mode)
        self._mode = mode
        if mode in ["standard", "logo"]:
            self._setscrollregion(-self.canvwidth//2, -self.canvheight//2,
                                       self.canvwidth//2, self.canvheight//2)
            self.xscale = self.yscale = 1.0
        self.reset()

    def setworldcoordinates(self, llx, lly, urx, ury):
        """Set up a user-defined coordinate system.

        llx and lly are the x and y coordinates of the lower left corner of
        the canvas. urx and ury are the x and y coordinates of the upper
        right corner. Switch to mode "world" if necessary, which performs a
        reset. If mode "world" is already active, all drawings are redrawn
        according to the new coordinates. In user-defined coordinate
        systems, angles may appear distorted, see mode().

        Arguments:
            llx -- a number
            lly -- a number
            urx -- a number
            ury -- a number

        Example (for a TurtleScreen instance named screen):
            >>> screen.reset()
            >>> screen.setworldcoordinates(-50,-7.5,50,7.5)
            >>> for _ in range(72):
            ...     left(10)
            ...
            >>> for _ in range(8):
            ...     left(45); fd(2)   # a regular octagon
        """
        if self.mode() != "world":
            self.mode("world")
        xspan = float(urx - llx)
        yspan = float(ury - lly)
        wx, wy = self._window_size()
        self.screensize(wx-20, wy-20)
        oldxscale, oldyscale = self.xscale, self.yscale
        self.xscale = self.canvwidth / xspan
        self.yscale = self.canvheight / yspan
        srx1 = llx * self.xscale
        sry1 = -ury * self.yscale
        srx2 = self.canvwidth + srx1
        sry2 = self.canvheight + sry1
        self._setscrollregion(srx1, sry1, srx2, sry2)
        self._rescale(self.xscale/oldxscale, self.yscale/oldyscale)
        self.update()

    def register_shape(self, name, shape=None):
        """Add a turtle shape to the TurtleScreen's shape list.

        Aliases: register_shape | addshape

        It can be called in four different ways:

        (1) name is the name of an image file (PNG, GIF, PGM, and PPM) and
            shape is None. Install the corresponding image shape.
        (2) name is an arbitrary string and shape is the name of an image
            file (PNG, GIF, PGM, and PPM). Install the corresponding image
            shape.
        (3) name is an arbitrary string and shape is a tuple of pairs of
            coordinates. Install the corresponding polygon shape.
        (4) name is an arbitrary string and shape is a (compound) Shape
            object. Install the corresponding compound shape.

        Image shapes do not rotate when turning the turtle, so they do not
        display the heading of the turtle. To use a registered shape, call
        shape() with its name.

        Arguments:
            name -- a string
            shape -- a string, a tuple of pairs of numbers, a Shape object
                     or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.register_shape("turtle.gif")
            >>> screen.register_shape("turtle", "turtle.gif")
            >>> screen.register_shape("triangle", ((5,-3), (0,5), (-5,-3)))
        """
        if shape is None:
            shape = Shape("image", self._image(name))
        elif isinstance(shape, str):
            shape = Shape("image", self._image(shape))
        elif isinstance(shape, tuple):
            shape = Shape("polygon", shape)
        ## else shape assumed to be Shape-instance
        self._shapes[name] = shape

    def _colorstr(self, color):
        """Return the color string corresponding to color.

        color may be a string or a tuple of three numbers, each between 0 and
        the current colormode.

        If color doesn't represent a color, an error is raised.
        """
        if len(color) == 1:
            color = color[0]
        if isinstance(color, str):
            if self._iscolorstring(color) or color == "":
                return color
            else:
                raise TurtleGraphicsError("bad color string: %s" % str(color))
        try:
            r, g, b = color
        except (TypeError, ValueError):
            raise TurtleGraphicsError("bad color arguments: %s" % str(color))
        if self._colormode == 1.0:
            r, g, b = [round(255.0*x) for x in (r, g, b)]
        if not ((0 <= r <= 255) and (0 <= g <= 255) and (0 <= b <= 255)):
            raise TurtleGraphicsError("bad color sequence: %s" % str(color))
        return "#%02x%02x%02x" % (r, g, b)

    def _color(self, cstr):
        if not cstr.startswith("#"):
            return cstr
        if len(cstr) == 7:
            cl = [int(cstr[i:i+2], 16) for i in (1, 3, 5)]
        elif len(cstr) == 4:
            cl = [16*int(cstr[h], 16) for h in cstr[1:]]
        else:
            raise TurtleGraphicsError("bad colorstring: %s" % cstr)
        return tuple(c * self._colormode/255 for c in cl)

    def colormode(self, cmode=None):
        """Return the colormode or set it to 1.0 or 255.

        After setting it, the r, g and b values of color triples have to
        be between 0 and cmode.

        Argument:
            cmode -- a number or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.colormode(1)
            >>> turtle.pencolor(240, 160, 80)
            Traceback (most recent call last):
                 ...
            TurtleGraphicsError: bad color sequence: (240, 160, 80)
            >>> screen.colormode()
            1.0
            >>> screen.colormode(255)
            >>> screen.colormode()
            255
            >>> turtle.pencolor(240,160,80)
        """
        if cmode is None:
            return self._colormode
        if cmode == 1.0:
            self._colormode = float(cmode)
        elif cmode == 255:
            self._colormode = int(cmode)

    def reset(self):
        """Reset all turtles on the screen to their initial state.

        Aliases: reset | resetscreen

        As a function, this method is only available under the name
        resetscreen. The function reset is derived from the Turtle method
        reset().
        """
        for turtle in self._turtles:
            turtle._setmode(self._mode)
            turtle.reset()

    def turtles(self):
        """Return the list of turtles on the screen.

        Example (for a TurtleScreen instance named screen):
            >>> for turtle in screen.turtles():
            ...     turtle.color("red")
        """
        return self._turtles

    def bgcolor(self, *args):
        """Return or set the background color of the TurtleScreen.

        Four input formats are allowed:
          - bgcolor()
            Return the current background color as a color specification
            string or as a tuple (see example).  May be used as input
            to another color(), pencolor(), fillcolor() or bgcolor() call.
          - bgcolor(colorstring)
            Set the background color to colorstring, which is a Tk color
            specification string, such as "red", "yellow", or "#33cc8c".
          - bgcolor((r, g, b))
            Set the background color to the RGB color represented by
            the tuple of r, g, and b.  Each of r, g, and b must be
            between 0 and colormode, where colormode is either 1.0 or 255
            (see colormode()).
          - bgcolor(r, g, b)
            Set the background color to the RGB color represented by
            r, g, and b.  Each of r, g, and b must be between 0 and
            colormode.

        Example (for a TurtleScreen instance named screen):
            >>> screen.bgcolor("orange")
            >>> screen.bgcolor()
            'orange'
            >>> screen.colormode(255)
            >>> screen.bgcolor("#800080")
            >>> screen.bgcolor()
            (128.0, 0.0, 128.0)
        """
        if args:
            color = self._colorstr(args)
        else:
            color = None
        color = self._bgcolor(color)
        if color is not None:
            color = self._color(color)
        return color

    def tracer(self, n=None, delay=None):
        """Turn turtle animation on or off and set the drawing delay.

        If n is given, only every n-th regular screen update is performed,
        which can be used to speed up the drawing of complex graphics. If
        n is 0, animation is turned off and the screen is only updated by
        calling update(). If delay is given, it sets the drawing delay, see
        delay(). When called without arguments, return the current value
        of n.

        Arguments:
            n -- a nonnegative integer or None
            delay -- a nonnegative integer or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.tracer(8, 25)
            >>> dist = 2
            >>> for i in range(200):
            ...     fd(dist)
            ...     rt(90)
            ...     dist += 2
        """
        if n is None:
            return self._tracing
        self._tracing = int(n)
        self._updatecounter = 0
        if delay is not None:
            self._delayvalue = int(delay)
        if self._tracing:
            self.update()

    def delay(self, delay=None):
        """Return or set the drawing delay in milliseconds.

        This is approximately the time interval between two consecutive
        canvas updates. The longer the drawing delay, the slower the
        animation.

        Argument:
            delay -- a nonnegative integer or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.delay()
            10
            >>> screen.delay(5)
            >>> screen.delay()
            5
        """
        if delay is None:
            return self._delayvalue
        self._delayvalue = int(delay)

    @contextmanager
    def no_animation(self):
        """Temporarily turn off turtle animation.

        The code inside the with block is not animated. Once the block is
        exited, the drawing appears. This is useful for drawing complex
        shapes where even the fastest speed setting is too slow.

        Example (for a TurtleScreen instance named screen):
            >>> with screen.no_animation():
            ...     for dist in range(2, 400, 2):
            ...         fd(dist)
            ...         rt(90)
        """
        tracer = self.tracer()
        try:
            self.tracer(0)
            yield
        finally:
            self.tracer(tracer)

    def _incrementudc(self):
        """Increment the update counter."""
        if not TurtleScreen._RUNNING:
            TurtleScreen._RUNNING = True
            raise Terminator
        if self._tracing > 0:
            self._updatecounter += 1
            self._updatecounter %= self._tracing

    def update(self):
        """Perform a TurtleScreen update."""
        tracing = self._tracing
        self._tracing = True
        for t in self.turtles():
            t._update_data()
            t._drawturtle()
        self._tracing = tracing
        self._update()

    def window_width(self):
        """Return the width of the turtle window.

        Example (for a TurtleScreen instance named screen):
            >>> screen.window_width()
            640
        """
        return self._window_size()[0]

    def window_height(self):
        """Return the height of the turtle window.

        Example (for a TurtleScreen instance named screen):
            >>> screen.window_height()
            480
        """
        return self._window_size()[1]

    def getcanvas(self):
        """Return the Canvas of this TurtleScreen.

        Example (for a Screen instance named screen):
            >>> cv = screen.getcanvas()
            >>> cv
            <turtle.ScrolledCanvas object ...>
        """
        return self.cv

    def getshapes(self):
        """Return a list of names of all currently available turtle shapes.

        Example (for a TurtleScreen instance named screen):
            >>> screen.getshapes()
            ['arrow', 'blank', 'circle', ..., 'turtle']
        """
        return sorted(self._shapes.keys())

    def onclick(self, fun, btn=1, add=None):
        """Bind fun to mouse-click events on this screen.

        Aliases: onclick | onscreenclick

        fun is called with the coordinates of the clicked point on the
        canvas. If fun is None, existing bindings are removed. btn is the
        number of the mouse button and defaults to 1, the left mouse
        button. If add is True, a new binding is added, otherwise it
        replaces a former binding. As a function, this method is only
        available under the name onscreenclick. The function onclick is
        derived from the Turtle method onclick.

        Arguments:
            fun -- a function with two arguments or None
            btn -- an integer
            add -- a boolean or None

        Example (for a TurtleScreen instance named screen):
            >>> screen.onscreenclick(turtle.goto)
            >>> # Subsequently clicking into the TurtleScreen will
            >>> # make the turtle move to the clicked point.
            >>> screen.onscreenclick(None)  # remove event binding again
        """
        self._onscreenclick(fun, btn, add)

    def onkey(self, fun, key):
        """Bind fun to key-release event of key.

        Arguments:
        fun -- a function with no arguments
        key -- a string: key (e.g. "a") or key-symbol (e.g. "space")

        In order to be able to register key-events, TurtleScreen
        must have focus. (See method listen.)

        Example (for a TurtleScreen instance named screen):

        >>> def f():
        ...     fd(50)
        ...     lt(60)
        ...
        >>> screen.onkey(f, "Up")
        >>> screen.listen()

        Subsequently the turtle can be moved by repeatedly pressing
        the up-arrow key, consequently drawing a hexagon

        """
        if fun is None:
            if key in self._keys:
                self._keys.remove(key)
        elif key not in self._keys:
            self._keys.append(key)
        self._onkeyrelease(fun, key)

    def onkeypress(self, fun, key=None):
        """Bind fun to key-press event of key if key is given,
        or to any key-press-event if no key is given.

        Arguments:
        fun -- a function with no arguments
        key -- a string: key (e.g. "a") or key-symbol (e.g. "space")

        In order to be able to register key-events, TurtleScreen
        must have focus. (See method listen.)

        Example (for a TurtleScreen instance named screen
        and a Turtle instance named turtle):

        >>> def f():
        ...     fd(50)
        ...     lt(60)
        ...
        >>> screen.onkeypress(f, "Up")
        >>> screen.listen()

        Subsequently the turtle can be moved by repeatedly pressing
        the up-arrow key, or by keeping pressed the up-arrow key.
        consequently drawing a hexagon.
        """
        if fun is None:
            if key in self._keys:
                self._keys.remove(key)
        elif key is not None and key not in self._keys:
            self._keys.append(key)
        self._onkeypress(fun, key)

    def listen(self, xdummy=None, ydummy=None):
        """Set focus on TurtleScreen (in order to collect key-events)

        No arguments.
        Dummy arguments are provided in order
        to be able to pass listen to the onclick method.

        Example (for a TurtleScreen instance named screen):
        >>> screen.listen()
        """
        self._listen()

    def ontimer(self, fun, t=0):
        """Install a timer, which calls fun after t milliseconds.

        Arguments:
        fun -- a function with no arguments.
        t -- a number >= 0

        Example (for a TurtleScreen instance named screen):

        >>> running = True
        >>> def f():
        ...     if running:
        ...             fd(50)
        ...             lt(60)
        ...             screen.ontimer(f, 250)
        ...
        >>> f()   # makes the turtle marching around
        >>> running = False
        """
        self._ontimer(fun, t)

    def bgpic(self, picname=None):
        """Set background image or return name of current backgroundimage.

        Optional argument:
        picname -- a string, name of an image file (PNG, GIF, PGM, and PPM) or "nopic".

        If picname is a filename, set the corresponding image as background.
        If picname is "nopic", delete backgroundimage, if present.
        If picname is None, return the filename of the current backgroundimage.

        Example (for a TurtleScreen instance named screen):
        >>> screen.bgpic()
        'nopic'
        >>> screen.bgpic("landscape.gif")
        >>> screen.bgpic()
        'landscape.gif'
        """
        if picname is None:
            return self._bgpicname
        if picname not in self._bgpics:
            self._bgpics[picname] = self._image(picname)
        self._setbgpic(self._bgpic, self._bgpics[picname])
        self._bgpicname = picname

    def screensize(self, canvwidth=None, canvheight=None, bg=None):
        """Resize the canvas the turtles are drawing on.

        Optional arguments:
        canvwidth -- positive integer, new width of canvas in pixels
        canvheight --  positive integer, new height of canvas in pixels
        bg -- colorstring or color-tuple, new backgroundcolor
        If no arguments are given, return current (canvaswidth, canvasheight)

        Do not alter the drawing window. To observe hidden parts of
        the canvas use the scrollbars. (Can make visible those parts
        of a drawing, which were outside the canvas before!)

        Example (for a Turtle instance named turtle):
        >>> turtle.screensize(2000,1500)
        >>> # e.g. to search for an erroneously escaped turtle ;-)
        """
        return self._resize(canvwidth, canvheight, bg)

    def save(self, filename, *, overwrite=False):
        """Save the drawing as a PostScript file

        Arguments:
        filename -- a string, the path of the created file.
                    Must end with '.ps' or '.eps'.

        Optional arguments:
        overwrite -- boolean, if true, then existing files will be overwritten

        Example (for a TurtleScreen instance named screen):
        >>> screen.save('my_drawing.eps')
        """
        filename = Path(filename)
        if not filename.parent.exists():
            raise FileNotFoundError(
                f"The directory '{filename.parent}' does not exist."
                " Cannot save to it."
            )
        if not overwrite and filename.exists():
            raise FileExistsError(
                f"The file '{filename}' already exists. To overwrite it use"
                " the 'overwrite=True' argument of the save function."
            )
        if (ext := filename.suffix) not in {".ps", ".eps"}:
            raise ValueError(
                f"Unknown file extension: '{ext}',"
                 " must be one of {'.ps', '.eps'}"
            )

        raise NotImplementedError(
            "PostScript export needs Tk's canvas; the Vulkan backend "
            "does not provide it")

    onscreenclick = onclick
    resetscreen = reset
    clearscreen = clear
    addshape = register_shape
    onkeyrelease = onkey

class TNavigator:
    """The navigation part of RawTurtle.

    Implements methods for turtle movement.
    """
    START_ORIENTATION = {
        "standard": Vec2D(1.0, 0.0),
        "world"   : Vec2D(1.0, 0.0),
        "logo"    : Vec2D(0.0, 1.0),
    }
    DEFAULT_MODE = "standard"
    DEFAULT_ANGLEOFFSET = 0
    DEFAULT_ANGLEORIENT = 1

    def __init__(self, mode=DEFAULT_MODE):
        self._angleOffset = self.DEFAULT_ANGLEOFFSET
        self._angleOrient = self.DEFAULT_ANGLEORIENT
        self._mode = mode
        self.undobuffer = None
        self.degrees()
        self._mode = None
        self._setmode(mode)
        TNavigator.reset(self)

    def reset(self):
        """Reset the turtle to its initial values.

        Will be overwritten by the child class.
        """
        self._position = Vec2D(0.0, 0.0)
        self._orient =  TNavigator.START_ORIENTATION[self._mode]

    def _setmode(self, mode=None):
        """Set the turtle's mode to 'standard', 'world' or 'logo'."""
        if mode is None:
            return self._mode
        if mode not in ["standard", "logo", "world"]:
            return
        self._mode = mode
        if mode in ["standard", "world"]:
            self._angleOffset = 0
            self._angleOrient = 1
        else: # mode == "logo":
            self._angleOffset = self._fullcircle/4.
            self._angleOrient = -1

    def _setDegreesPerAU(self, fullcircle):
        """Helper function for degrees() and radians()."""
        self._fullcircle = fullcircle
        self._degreesPerAU = 360/fullcircle
        if self._mode == "standard":
            self._angleOffset = 0
        else:
            self._angleOffset = fullcircle/4.

    def degrees(self, fullcircle=360.0):
        """Set the angle measurement units to degrees.

        The number of degrees in a full circle is set to fullcircle, which
        defaults to 360.

        Argument:
            fullcircle -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.left(90)
            >>> turtle.heading()
            90.0

            >>> # Change angle measurement unit to grad (also known as gon,
            >>> # grade, or gradian and equals 1/100-th of the right angle.)
            >>> turtle.degrees(400.0)
            >>> turtle.heading()
            100.0
            >>> turtle.degrees(360)
            >>> turtle.heading()
            90.0
        """
        self._setDegreesPerAU(fullcircle)

    def radians(self):
        """Set the angle measurement units to radians.

        Equivalent to degrees(2 * math.pi).

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.left(90)
            >>> turtle.heading()
            90.0
            >>> turtle.radians()
            >>> turtle.heading()
            1.5707963267948966
        """
        self._setDegreesPerAU(math.tau)

    def _go(self, distance):
        """Move the turtle forward by the specified distance."""
        ende = self._position + self._orient * distance
        self._goto(ende)

    def _rotate(self, angle):
        """Turn the turtle counterclockwise by specified angle, if the angle > 0."""
        angle *= self._degreesPerAU
        self._orient = self._orient.rotate(angle)

    def _goto(self, end):
        """Move the turtle to the end position."""
        self._position = end

    @contextmanager
    def _undo_sequence(self):
        """Record the enclosed actions as a single undo step."""
        undobuffer = self.undobuffer
        if not undobuffer or undobuffer.cumulate:
            yield
            return
        undobuffer.push(["seq"])
        undobuffer.cumulate = True
        try:
            yield
        finally:
            undobuffer.cumulate = False

    def teleport(self, x=None, y=None, *, fill_gap: bool = False) -> None:
        """To be overwritten by the child class RawTurtle.

        Includes no TPen references.
        """
        new_x = x if x is not None else self._position[0]
        new_y = y if y is not None else self._position[1]
        self._position = Vec2D(new_x, new_y)

    def forward(self, distance):
        """Move the turtle forward by the specified distance.

        Aliases: forward | fd

        The turtle moves in the direction it is headed.

        Argument:
            distance -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.position()
            (0.00,0.00)
            >>> turtle.forward(25)
            >>> turtle.position()
            (25.00,0.00)
            >>> turtle.forward(-75)
            >>> turtle.position()
            (-50.00,0.00)
        """
        self._go(distance)

    def back(self, distance):
        """Move the turtle backward by distance.

        Aliases: back | backward | bk

        The turtle moves opposite to the direction it is headed.
        The turtle's heading does not change.

        Argument:
            distance -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.position()
            (0.00,0.00)
            >>> turtle.backward(30)
            >>> turtle.position()
            (-30.00,0.00)
        """
        self._go(-distance)

    def right(self, angle):
        """Turn the turtle right by the specified angle.

        Aliases: right | rt

        The angle is measured in degrees by default; the unit can be
        changed with degrees() or radians(). How the heading is measured
        depends on the turtle mode, see mode().

        Argument:
            angle -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.heading()
            22.0
            >>> turtle.right(45)
            >>> turtle.heading()
            337.0
        """
        self._rotate(-angle)

    def left(self, angle):
        """Turn the turtle left by the specified angle.

        Aliases: left | lt

        The angle is measured in degrees by default; the unit can be
        changed with degrees() or radians(). How the heading is measured
        depends on the turtle mode, see mode().

        Argument:
            angle -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.heading()
            22.0
            >>> turtle.left(45)
            >>> turtle.heading()
            67.0
        """
        self._rotate(angle)

    def pos(self):
        """Return the turtle's current location (x,y) as a Vec2D vector.

        Aliases: pos | position

        Example (for a Turtle instance named turtle):
            >>> turtle.pos()
            (0.00,240.00)
        """
        return self._position

    def xcor(self):
        """Return the turtle's x coordinate.

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.left(50)
            >>> turtle.forward(100)
            >>> print(round(turtle.xcor(), 5))
            64.27876
        """
        return self._position[0]

    def ycor(self):
        """Return the turtle's y coordinate

        Example (for a Turtle instance named turtle):
            >>> reset()
            >>> turtle.left(60)
            >>> turtle.forward(100)
            >>> print(round(turtle.ycor(), 5))
            86.60254
        """
        return self._position[1]


    def goto(self, x, y=None):
        """Move the turtle to an absolute position.

        Aliases: goto | setpos | setposition

        If y is None, x must be a pair of coordinates or a Vec2D, for
        example as returned by pos(). If the pen is down, a line is drawn.
        The turtle's heading does not change.

        Arguments:
            x -- a number or a pair/vector of numbers
            y -- a number or None

        Example (for a Turtle instance named turtle):
            >>> tp = turtle.pos()
            >>> tp
            (0.00,0.00)
            >>> turtle.goto(60,30)
            >>> turtle.pos()
            (60.00,30.00)
            >>> turtle.goto((20,80))
            >>> turtle.pos()
            (20.00,80.00)
            >>> turtle.goto(tp)
            >>> turtle.pos()
            (0.00,0.00)
        """
        if y is None:
            self._goto(Vec2D(*x))
        else:
            self._goto(Vec2D(x, y))

    def home(self):
        """Move the turtle to the origin, coordinates (0,0).

        The turtle's heading is set to its start orientation, which
        depends on the turtle mode, see mode().

        Example (for a Turtle instance named turtle):
            >>> turtle.heading()
            90.0
            >>> turtle.position()
            (0.00,-10.00)
            >>> turtle.home()
            >>> turtle.position()
            (0.00,0.00)
            >>> turtle.heading()
            0.0
        """
        self.goto(0, 0)
        self.setheading(0)

    def setx(self, x):
        """Set the turtle's x coordinate to x.

        The y coordinate is unchanged.

        Argument:
            x -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.position()
            (0.00,240.00)
            >>> turtle.setx(10)
            >>> turtle.position()
            (10.00,240.00)
        """
        self._goto(Vec2D(x, self._position[1]))

    def sety(self, y):
        """Set the turtle's y coordinate to y.

        The x coordinate is unchanged.

        Argument:
            y -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.position()
            (0.00,40.00)
            >>> turtle.sety(-10)
            >>> turtle.position()
            (0.00,-10.00)
        """
        self._goto(Vec2D(self._position[0], y))

    def distance(self, x, y=None):
        """Return the distance from the turtle to (x,y) in turtle step units.

        If y is None, x must be a pair of coordinates, a Vec2D, for example
        as returned by pos(), or another turtle.

        Arguments:
            x -- a number or a pair/vector of numbers or a turtle instance
            y -- a number if x is a number, else None

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.distance(30,40)
            50.0
            >>> turtle.distance((30,40))
            50.0
            >>> joe = Turtle()
            >>> joe.forward(77)
            >>> turtle.distance(joe)
            77.0
        """
        if y is not None:
            pos = Vec2D(x, y)
        if isinstance(x, Vec2D):
            pos = x
        elif isinstance(x, tuple):
            pos = Vec2D(*x)
        elif isinstance(x, TNavigator):
            pos = x._position
        return abs(pos - self._position)

    def towards(self, x, y=None):
        """Return the angle of the line from the turtle's position to (x,y).

        If y is None, x must be a pair of coordinates, a Vec2D, for example
        as returned by pos(), or another turtle. The angle is measured from
        the turtle's start orientation, which depends on the turtle mode,
        see mode().

        Arguments:
            x -- a number or a pair/vector of numbers or a turtle instance
            y -- a number if x is a number, else None

        Example (for a Turtle instance named turtle):
            >>> turtle.goto(10, 10)
            >>> turtle.towards(0,0)
            225.0
        """
        if y is not None:
            pos = Vec2D(x, y)
        if isinstance(x, Vec2D):
            pos = x
        elif isinstance(x, tuple):
            pos = Vec2D(*x)
        elif isinstance(x, TNavigator):
            pos = x._position
        x, y = pos - self._position
        result = round(math.degrees(math.atan2(y, x)), 10) % 360.0
        result /= self._degreesPerAU
        return (self._angleOffset + self._angleOrient*result) % self._fullcircle

    def heading(self):
        """Return the turtle's current heading.

        The value depends on the turtle mode, see mode().

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.left(67)
            >>> turtle.heading()
            67.0
        """
        x, y = self._orient
        result = round(math.degrees(math.atan2(y, x)), 10) % 360.0
        result /= self._degreesPerAU
        return (self._angleOffset + self._angleOrient*result) % self._fullcircle

    def setheading(self, to_angle):
        """Set the turtle's heading to to_angle.

        Aliases: setheading | seth

        Here are some common directions in degrees:

             standard mode       logo mode
          -------------------|---------------
               0 - east           0 - north
              90 - north         90 - east
             180 - west         180 - south
             270 - south        270 - west

        Argument:
            to_angle -- a number

        Example (for a Turtle instance named turtle):
            >>> turtle.setheading(90)
            >>> turtle.heading()
            90.0
        """
        angle = (to_angle - self.heading()) * self._angleOrient
        full = self._fullcircle
        angle = (angle+full/2.)%full - full/2.
        self._rotate(angle)

    def circle(self, radius, extent = None, steps = None):
        """Draw a circle with the given radius.

        The center is radius units left of the turtle; extent, an angle,
        determines which part of the circle is drawn. If extent is not
        given, draw the entire circle. If extent is not a full circle, one
        endpoint of the arc is the current pen position. Draw the arc in
        the counterclockwise direction if radius is positive, otherwise in
        the clockwise direction. Finally, the turtle's heading is changed by
        extent.

        As the circle is approximated by an inscribed regular polygon,
        steps determines the number of steps to use. If not given, it
        will be calculated automatically. May be used to draw regular
        polygons.

        Arguments:
            radius -- a number
            extent -- a number or None
            steps -- an integer or None

        Example (for a Turtle instance named turtle):
            >>> turtle.circle(50)
            >>> turtle.circle(120, 180)  # draw a semicircle
        """
        speed = self.speed()
        if extent is None:
            extent = self._fullcircle
        if steps is None:
            frac = abs(extent)/self._fullcircle
            steps = 1 + int(min(11 + abs(radius) / 6.0, 59.0) * frac)
        w = 1.0 * extent / steps
        w2 = 0.5 * w
        l = 2.0 * radius * math.sin(math.radians(w2)*self._degreesPerAU)
        if radius < 0:
            l, w, w2 = -l, -w, -w2
        tr = self._tracer()
        dl = self._delay()
        with self._undo_sequence():
            if speed == 0:
                self._tracer(0, 0)
            else:
                self.speed(0)
            self._rotate(w2)
            for i in range(steps):
                self.speed(speed)
                self._go(l)
                self.speed(0)
                self._rotate(w)
            self._rotate(-w2)
            if speed == 0:
                self._tracer(tr, dl)
            self.speed(speed)

    # Three dummy methods to be implemented by the child class:

    def speed(self, s=0):
        """Dummy method - to be overwritten by the child class."""
    def _tracer(self, a=None, b=None):
        """Dummy method - to be overwritten by the child class."""
    def _delay(self, n=None):
        """Dummy method - to be overwritten by the child class."""

    # Aliases for the commonly used commands:

    fd = forward
    bk = back
    backward = back
    rt = right
    lt = left
    position = pos
    setpos = goto
    setposition = goto
    seth = setheading


class TPen:
    """Drawing part of the RawTurtle.

    Implements drawing properties.
    """

    def __init__(self, resizemode=_CFG["resizemode"]):
        self._resizemode = resizemode # or "user" or "noresize"
        self.undobuffer = None
        TPen._reset(self)

    def _reset(self, pencolor=_CFG["pencolor"],
                     fillcolor=_CFG["fillcolor"]):
        self._pensize = 1
        self._shown = True
        self._pencolor = pencolor
        self._fillcolor = fillcolor
        self._drawing = True
        self._speed = 3
        self._stretchfactor = (1., 1.)
        self._shearfactor = 0.
        self._tilt = 0.
        self._shapetrafo = (1., 0., 0., 1.)
        self._outlinewidth = 1

    def resizemode(self, rmode=None):
        """Set the resizemode to "auto", "user" or "noresize".

        If rmode is not given, return the current resizemode. The
        different resizemodes have the following effects:

          - "auto": the turtle is resized according to the value of
            pensize().
          - "user": the turtle is resized according to the stretch factors
            and outline width, which are set by shapesize().
          - "noresize": the turtle is not resized.

        resizemode("user") is called by shapesize() when used with
        arguments.

        Argument:
            rmode -- a string or None

        Example (for a Turtle instance named turtle):
            >>> turtle.resizemode()
            'noresize'
            >>> turtle.resizemode("auto")
            >>> turtle.resizemode()
            'auto'
        """
        if rmode is None:
            return self._resizemode
        rmode = rmode.lower()
        if rmode in ["auto", "user", "noresize"]:
            self.pen(resizemode=rmode)

    def pensize(self, width=None):
        """Return or set the line thickness.

        Aliases: pensize | width

        If width is not given, return the current pensize. If resizemode
        is set to "auto" and the turtle shape is a polygon, that polygon is
        drawn with the same line thickness.

        Argument:
            width -- a positive number or None

        Example (for a Turtle instance named turtle):
            >>> turtle.pensize()
            1
            >>> turtle.pensize(10)   # from here on lines of width 10 are drawn
        """
        if width is None:
            return self._pensize
        self.pen(pensize=width)


    def penup(self):
        """Lift the pen.

        Aliases: penup | pu | up

        The turtle does not draw when it moves.
        """
        if not self._drawing:
            return
        self.pen(pendown=False)

    def pendown(self):
        """Lower the pen.

        Aliases: pendown | pd | down

        The turtle draws a line when it moves.
        """
        if self._drawing:
            return
        self.pen(pendown=True)

    def isdown(self):
        """Return True if the pen is down, False if it's up.

        Example (for a Turtle instance named turtle):
            >>> turtle.penup()
            >>> turtle.isdown()
            False
            >>> turtle.pendown()
            >>> turtle.isdown()
            True
        """
        return self._drawing

    def speed(self, speed=None):
        """Return or set the turtle's speed.

        If speed is not given, return the current speed. Otherwise set the
        turtle's speed to an integer from 0 to 10. If speed is a number
        greater than 10 or smaller than 0.5, the speed is set to 0. You
        can also use these names instead of numbers:

            "fastest": 0
            "fast": 10
            "normal": 6
            "slow": 3
            "slowest": 1

        Speeds from 1 to 10 give increasingly faster animation of line
        drawing and turtle turning. A speed of 0 means that no animation
        takes place: forward() and back() make the turtle jump, and
        likewise left() and right() make the turtle turn instantly.

        Argument:
            speed -- an integer, a string or None

        Example (for a Turtle instance named turtle):
            >>> turtle.speed()
            3
            >>> turtle.speed('normal')
            >>> turtle.speed()
            6
            >>> turtle.speed(9)
            >>> turtle.speed()
            9
        """
        speed_strings = {
            'fastest': 0,
            'fast': 10,
            'normal': 6,
            'slow': 3,
            'slowest': 1,
        }

        if speed is None:
            return self._speed
        if speed in speed_strings:
            speed = speed_strings[speed]
        elif 0.5 < speed < 10.5:
            speed = int(round(speed))
        else:
            speed = 0
        self.pen(speed=speed)

    def color(self, *args):
        """Return or set the pencolor and fillcolor.

        Several input formats are allowed. They use 0 to 3 arguments as follows:
          - color()
            Return the current pencolor and the current fillcolor as
            a pair of color specification strings or tuples as returned
            by pencolor() and fillcolor().
          - color(colorstring), color((r,g,b)), color(r,g,b)
            Inputs as in pencolor(). Set both the pencolor and the
            fillcolor to the given value.
          - color(colorstring1, colorstring2), color((r1,g1,b1), (r2,g2,b2))
            Equivalent to pencolor(colorstring1) and fillcolor(colorstring2)
            and analogously if the other input format is used.

        If the turtle shape is a polygon, the outline and interior of that
        polygon are drawn with the newly set colors. For more information,
        see pencolor() and fillcolor().

        Example (for a Turtle instance named turtle):
            >>> turtle.color("red", "green")
            >>> turtle.color()
            ('red', 'green')
            >>> colormode(255)
            >>> turtle.color("#285078", "#a0c8f0")
            >>> turtle.color()
            ((40.0, 80.0, 120.0), (160.0, 200.0, 240.0))
        """
        if args:
            l = len(args)
            if l == 1:
                pcolor = fcolor = args[0]
            elif l == 2:
                pcolor, fcolor = args
            elif l == 3:
                pcolor = fcolor = args
            pcolor = self._colorstr(pcolor)
            fcolor = self._colorstr(fcolor)
            self.pen(pencolor=pcolor, fillcolor=fcolor)
        else:
            return self._color(self._pencolor), self._color(self._fillcolor)

    def pencolor(self, *args):
        """Return or set the pencolor.

        Four input formats are allowed:
          - pencolor()
            Return the current pencolor as color specification string or
            as a tuple (see example).  May be used as input to another
            color(), pencolor(), fillcolor() or bgcolor() call.
          - pencolor(colorstring)
            Set the pencolor to colorstring, which is a Tk color
            specification string, such as "red", "yellow", or "#33cc8c".
          - pencolor((r, g, b))
            Set the pencolor to the RGB color represented by the tuple of
            r, g, and b.  Each of r, g, and b must be between 0 and
            colormode, where colormode is either 1.0 or 255 (see
            colormode()).
          - pencolor(r, g, b)
            Set the pencolor to the RGB color represented by r, g, and b.
            Each of r, g, and b must be between 0 and colormode.

        If the turtle shape is a polygon, the outline of that polygon is
        drawn with the newly set pencolor.

        Example (for a Turtle instance named turtle):
            >>> turtle.pencolor("brown")
            >>> turtle.pencolor()
            'brown'
            >>> colormode(255)
            >>> turtle.pencolor("#32c18f")
            >>> turtle.pencolor()
            (50.0, 193.0, 143.0)
        """
        if args:
            color = self._colorstr(args)
            if color == self._pencolor:
                return
            self.pen(pencolor=color)
        else:
            return self._color(self._pencolor)

    def fillcolor(self, *args):
        """Return or set the fillcolor.

        Four input formats are allowed:
          - fillcolor()
            Return the current fillcolor as color specification string,
            possibly in tuple format (see example).  May be used as
            input to another color(), pencolor(), fillcolor() or bgcolor() call.
          - fillcolor(colorstring)
            Set the fillcolor to colorstring, which is a Tk color
            specification string, such as "red", "yellow", or "#33cc8c".
          - fillcolor((r, g, b))
            Set the fillcolor to the RGB color represented by the tuple of
            r, g, and b.  Each of r, g, and b must be between 0 and
            colormode, where colormode is either 1.0 or 255 (see
            colormode()).
          - fillcolor(r, g, b)
            Set the fillcolor to the RGB color represented by r, g, and b.
            Each of r, g, and b must be between 0 and colormode.

        If the turtle shape is a polygon, the interior of that polygon is
        drawn with the newly set fillcolor.

        Example (for a Turtle instance named turtle):
            >>> turtle.fillcolor("violet")
            >>> turtle.fillcolor()
            'violet'
            >>> colormode(255)
            >>> turtle.fillcolor("#ffffff")
            >>> turtle.fillcolor()
            (255.0, 255.0, 255.0)
        """
        if args:
            color = self._colorstr(args)
            if color == self._fillcolor:
                return
            self.pen(fillcolor=color)
        else:
            return self._color(self._fillcolor)

    def teleport(self, x=None, y=None, *, fill_gap: bool = False) -> None:
        """To be overwritten by the child class RawTurtle.

        Includes no TNavigator references.
        """
        pendown = self.isdown()
        if pendown:
            self.pen(pendown=False)
        self.pen(pendown=pendown)

    def showturtle(self):
        """Make the turtle visible.

        Aliases: showturtle | st
        """
        self.pen(shown=True)

    def hideturtle(self):
        """Make the turtle invisible.

        Aliases: hideturtle | ht

        If the pen is down, movement still draws.
        """
        self.pen(shown=False)

    def isvisible(self):
        """Return True if the turtle is visible, False if it's hidden.

        Example (for a Turtle instance named turtle):
            >>> turtle.hideturtle()
            >>> turtle.isvisible()
            False
            >>> turtle.showturtle()
            >>> turtle.isvisible()
            True
        """
        return self._shown

    def pen(self, pen=None, **pendict):
        """Return or set the pen's attributes.

        Arguments:
            pen -- a dictionary with some or all of the below listed keys.
            **pendict -- one or more keyword-arguments with the below
                         listed keys as keywords.

        Return or set the pen's attributes in a 'pen-dictionary'
        with the following key/value pairs:
           "shown"      :   True/False
           "pendown"    :   True/False
           "pencolor"   :   color-string or color-tuple
           "fillcolor"  :   color-string or color-tuple
           "pensize"    :   positive number
           "speed"      :   number in range 0..10
           "resizemode" :   "auto" or "user" or "noresize"
           "stretchfactor": (positive number, positive number)
           "shearfactor":   number
           "outline"    :   positive number
           "tilt"       :   number

        This dictionary can be used as argument for a subsequent
        pen()-call to restore the former pen-state. Moreover one
        or more of these attributes can be provided as keyword-arguments.
        This can be used to set several pen attributes in one statement.


        Examples (for a Turtle instance named turtle):
        >>> turtle.pen(fillcolor="black", pencolor="red", pensize=10)
        >>> turtle.pen()
        {'pensize': 10, 'shown': True, 'resizemode': 'auto', 'outline': 1,
        'pencolor': 'red', 'pendown': True, 'fillcolor': 'black',
        'stretchfactor': (1,1), 'speed': 3, 'shearfactor': 0.0}
        >>> penstate=turtle.pen()
        >>> turtle.color("yellow","")
        >>> turtle.penup()
        >>> turtle.pen()
        {'pensize': 10, 'shown': True, 'resizemode': 'auto', 'outline': 1,
        'pencolor': 'yellow', 'pendown': False, 'fillcolor': '',
        'stretchfactor': (1,1), 'speed': 3, 'shearfactor': 0.0}
        >>> p.pen(penstate, fillcolor="green")
        >>> p.pen()
        {'pensize': 10, 'shown': True, 'resizemode': 'auto', 'outline': 1,
        'pencolor': 'red', 'pendown': True, 'fillcolor': 'green',
        'stretchfactor': (1,1), 'speed': 3, 'shearfactor': 0.0}
        """
        _pd =  {"shown"         : self._shown,
                "pendown"       : self._drawing,
                "pencolor"      : self._pencolor,
                "fillcolor"     : self._fillcolor,
                "pensize"       : self._pensize,
                "speed"         : self._speed,
                "resizemode"    : self._resizemode,
                "stretchfactor" : self._stretchfactor,
                "shearfactor"   : self._shearfactor,
                "outline"       : self._outlinewidth,
                "tilt"          : self._tilt
               }

        if not (pen or pendict):
            return _pd

        if isinstance(pen, dict):
            p = pen
        else:
            p = {}
        p.update(pendict)

        _p_buf = {}
        for key in p:
            _p_buf[key] = _pd[key]

        if self.undobuffer:
            self.undobuffer.push(("pen", _p_buf))

        newLine = False
        if "pendown" in p:
            if self._drawing != p["pendown"]:
                newLine = True
        if "pencolor" in p:
            if isinstance(p["pencolor"], tuple):
                p["pencolor"] = self._colorstr((p["pencolor"],))
            if self._pencolor != p["pencolor"]:
                newLine = True
        if "pensize" in p:
            if self._pensize != p["pensize"]:
                newLine = True
        if newLine:
            self._newLine()
        if "pendown" in p:
            self._drawing = p["pendown"]
        if "pencolor" in p:
            self._pencolor = p["pencolor"]
        if "pensize" in p:
            self._pensize = p["pensize"]
        if "fillcolor" in p:
            if isinstance(p["fillcolor"], tuple):
                p["fillcolor"] = self._colorstr((p["fillcolor"],))
            self._fillcolor = p["fillcolor"]
        if "speed" in p:
            self._speed = p["speed"]
        if "resizemode" in p:
            self._resizemode = p["resizemode"]
        if "stretchfactor" in p:
            sf = p["stretchfactor"]
            if isinstance(sf, (int, float)):
                sf = (sf, sf)
            self._stretchfactor = sf
        if "shearfactor" in p:
            self._shearfactor = p["shearfactor"]
        if "outline" in p:
            self._outlinewidth = p["outline"]
        if "shown" in p:
            self._shown = p["shown"]
        if "tilt" in p:
            self._tilt = p["tilt"]
        if "stretchfactor" in p or "tilt" in p or "shearfactor" in p:
            scx, scy = self._stretchfactor
            shf = self._shearfactor
            sa, ca = math.sin(self._tilt), math.cos(self._tilt)
            self._shapetrafo = ( scx*ca, scy*(shf*ca + sa),
                                -scx*sa, scy*(ca - shf*sa))
        self._update()

    # Three dummy methods to be implemented by the child class:

    def _newLine(self, usePos = True):
        """Dummy method - to be overwritten by the child class."""
    def _update(self, count=True, forced=False):
        """Dummy method - to be overwritten by the child class."""
    def _color(self, args):
        """Dummy method - to be overwritten by the child class."""
    def _colorstr(self, args):
        """Dummy method - to be overwritten by the child class."""

    # Aliases for the commonly used commands:

    width = pensize
    up = penup
    pu = penup
    pd = pendown
    down = pendown
    st = showturtle
    ht = hideturtle


class _TurtleImage:
    """Helper class holding the canvas items that display a turtle's shape."""

    def __init__(self, screen, shapeIndex):
        self.screen = screen
        self._type = None
        self._setshape(shapeIndex)

    def _setshape(self, shapeIndex):
        screen = self.screen
        self.shapeIndex = shapeIndex
        if self._type == "polygon" == screen._shapes[shapeIndex]._type:
            return
        if self._type == "image" == screen._shapes[shapeIndex]._type:
            return
        if self._type in ["image", "polygon"]:
            screen._delete(self._item)
        elif self._type == "compound":
            for item in self._item:
                screen._delete(item)
        self._type = screen._shapes[shapeIndex]._type
        if self._type == "polygon":
            self._item = screen._createpoly()
        elif self._type == "image":
            self._item = screen._createimage(screen._shapes["blank"]._data)
        elif self._type == "compound":
            self._item = [screen._createpoly() for item in
                                          screen._shapes[shapeIndex]._data]


class RawTurtle(TPen, TNavigator):
    """A turtle that draws on the given canvas or TurtleScreen.

    Combines the navigation part (TNavigator) and the drawing part (TPen)
    and adds the animation of the turtle on the screen.
    """
    screens = []

    def __init__(self, canvas=None,
                 shape=_CFG["shape"],
                 undobuffersize=_CFG["undobuffersize"],
                 visible=_CFG["visible"]):
        if isinstance(canvas, _Screen):
            self.screen = canvas
        elif isinstance(canvas, TurtleScreen):
            if canvas not in RawTurtle.screens:
                RawTurtle.screens.append(canvas)
            self.screen = canvas
        elif isinstance(canvas, (ScrolledCanvas, Canvas)):
            for screen in RawTurtle.screens:
                if screen.cv == canvas:
                    self.screen = screen
                    break
            else:
                self.screen = TurtleScreen(canvas)
                RawTurtle.screens.append(self.screen)
        else:
            raise TurtleGraphicsError("bad canvas argument %s" % canvas)

        screen = self.screen
        TNavigator.__init__(self, screen.mode())
        TPen.__init__(self)
        screen._turtles.append(self)
        self.drawingLineItem = screen._createline()
        self.turtle = _TurtleImage(screen, shape)
        self._poly = None
        self._creatingPoly = False
        self._fillitem = self._fillpath = None
        self._shown = visible
        self._hidden_from_screen = False
        self.currentLineItem = screen._createline()
        self.currentLine = [self._position]
        self.items = [self.currentLineItem]
        self.stampItems = []
        self._undobuffersize = undobuffersize
        self.undobuffer = Tbuffer(undobuffersize)
        self._update()

    def reset(self):
        """Delete the turtle's drawings and re-center the turtle.

        The turtle's settings are restored to their default values.

        Example (for a Turtle instance named turtle):
            >>> turtle.goto(0,-22)
            >>> turtle.left(100)
            >>> turtle.position()
            (0.00,-22.00)
            >>> turtle.heading()
            100.0
            >>> turtle.reset()
            >>> turtle.position()
            (0.00,0.00)
            >>> turtle.heading()
            0.0
        """
        TNavigator.reset(self)
        TPen._reset(self)
        self._clear()
        self._drawturtle()
        self._update()

    def setundobuffer(self, size):
        """Set or disable the undo buffer.

        If size is an integer, an empty undo buffer of the given size is
        installed. size is the maximum number of turtle actions that can
        be undone by undo(). If size is None, the undo buffer is disabled.

        Argument:
            size -- an integer or None

        Example (for a Turtle instance named turtle):
            >>> turtle.setundobuffer(42)
        """
        if size is None or size <= 0:
            self.undobuffer = None
        else:
            self.undobuffer = Tbuffer(size)

    def undobufferentries(self):
        """Return the number of entries in the undo buffer.

        Example (for a Turtle instance named turtle):
            >>> while undobufferentries():
            ...     undo()
        """
        if self.undobuffer is None:
            return 0
        return self.undobuffer.nr_of_items()

    def _clear(self):
        """Delete all of the pen's drawings."""
        self._fillitem = self._fillpath = None
        for item in self.items:
            self.screen._delete(item)
        self.currentLineItem = self.screen._createline()
        self.currentLine = []
        if self._drawing:
            self.currentLine.append(self._position)
        self.items = [self.currentLineItem]
        self.clearstamps()
        self.setundobuffer(self._undobuffersize)


    def clear(self):
        """Delete the turtle's drawings from the screen.

        The state and position of the turtle as well as the drawings of
        other turtles are not affected.

        Example (for a Turtle instance named turtle):
            >>> turtle.clear()
        """
        self._clear()
        self._update()

    def _update_data(self):
        self.screen._incrementudc()
        if self.screen._updatecounter != 0:
            return
        if len(self.currentLine)>1:
            self.screen._drawline(self.currentLineItem, self.currentLine,
                                  self._pencolor, self._pensize)

    def _update(self):
        """Perform a Turtle-data update."""
        screen = self.screen
        if screen._tracing == 0:
            return
        elif screen._tracing == 1:
            self._update_data()
            self._drawturtle()
            screen._update()                  # TurtleScreenBase
            screen._delay(screen._delayvalue) # TurtleScreenBase
        else:
            self._update_data()
            if screen._updatecounter == 0:
                for t in screen.turtles():
                    t._drawturtle()
                screen._update()

    def _tracer(self, flag=None, delay=None):
        """Forward flag and delay to the screen's tracer() method."""
        return self.screen.tracer(flag, delay)

    def _color(self, args):
        return self.screen._color(args)

    def _colorstr(self, args):
        return self.screen._colorstr(args)

    def _cc(self, args):
        """Convert colortriples to hexstrings."""
        if isinstance(args, str):
            return args
        try:
            r, g, b = args
        except (TypeError, ValueError):
            raise TurtleGraphicsError("bad color arguments: %s" % str(args))
        if self.screen._colormode == 1.0:
            r, g, b = [round(255.0*x) for x in (r, g, b)]
        if not ((0 <= r <= 255) and (0 <= g <= 255) and (0 <= b <= 255)):
            raise TurtleGraphicsError("bad color sequence: %s" % str(args))
        return "#%02x%02x%02x" % (r, g, b)

    def teleport(self, x=None, y=None, *, fill_gap: bool = False) -> None:
        """Teleport, or instantly move, the turtle to an absolute position.

        Unlike goto(), no line is drawn. If x or y is not given, that
        coordinate is kept as it is. The turtle's heading does not change.

        If the turtle is filling a shape, the shape drawn so far is
        finished and filled before teleporting, and filling starts again
        at the new position. Pass fill_gap=True to keep filling one shape
        instead. The teleport then counts as an edge of the shape, as it
        would with goto().

        Arguments:
            x -- a number or None
            y -- a number or None
            fill_gap -- a boolean

        Example (for a Turtle instance named turtle):
            >>> tp = turtle.pos()
            >>> tp
            (0.00,0.00)
            >>> turtle.teleport(60)
            >>> turtle.pos()
            (60.00,0.00)
            >>> turtle.teleport(y=10)
            >>> turtle.pos()
            (60.00,10.00)
            >>> turtle.teleport(20, 30)
            >>> turtle.pos()
            (20.00,30.00)
        """
        pendown = self.isdown()
        was_filling = self.filling()
        with self._undo_sequence():
            if pendown:
                self.pen(pendown=False)
            if was_filling and not fill_gap:
                self.end_fill()
            new_x = x if x is not None else self._position[0]
            new_y = y if y is not None else self._position[1]
            if self.undobuffer:
                self.undobuffer.push(("teleport", self._position))
            self._position = Vec2D(new_x, new_y)
            self.pen(pendown=pendown)
            if was_filling and not fill_gap:
                self.begin_fill()

    def clone(self):
        """Create and return a clone of the turtle.

        The clone has the same position, heading and turtle properties.

        Example:
            >>> leonel = Turtle()
            >>> marco = leonel.clone()
        """
        screen = self.screen
        self._newLine(self._drawing)

        turtle = self.turtle
        self.screen = None
        self.turtle = None  # too make self deepcopy-able

        q = deepcopy(self)

        self.screen = screen
        self.turtle = turtle

        q.screen = screen
        q.turtle = _TurtleImage(screen, self.turtle.shapeIndex)

        screen._turtles.append(q)
        ttype = screen._shapes[self.turtle.shapeIndex]._type
        if ttype == "polygon":
            q.turtle._item = screen._createpoly()
        elif ttype == "image":
            q.turtle._item = screen._createimage(screen._shapes["blank"]._data)
        elif ttype == "compound":
            q.turtle._item = [screen._createpoly() for item in
                              screen._shapes[self.turtle.shapeIndex]._data]
        q.currentLineItem = screen._createline()
        q._update()
        return q

    def shape(self, name=None):
        """Set the turtle shape to the named shape.

        If name is not given, return the name of the current shape. The
        shape must exist in the TurtleScreen's shape dictionary. Initially
        there are the following shapes: "arrow", "turtle", "circle",
        "square", "triangle" and "classic". To add shapes, see the Screen
        method register_shape().

        Argument:
            name -- a string or None

        Example (for a Turtle instance named turtle):
            >>> turtle.shape()
            'classic'
            >>> turtle.shape("turtle")
            >>> turtle.shape()
            'turtle'
        """
        if name is None:
            return self.turtle.shapeIndex
        if not name in self.screen.getshapes():
            raise TurtleGraphicsError("There is no shape named %s" % name)
        self.turtle._setshape(name)
        self._update()

    def shapesize(self, stretch_wid=None, stretch_len=None, outline=None):
        """Return or set the turtle's stretch factors and outline width.

        Aliases: shapesize | turtlesize

        If no arguments are given, return the current values. Otherwise
        set resizemode to "user", so that the turtle is displayed
        stretched according to its stretch factors:

          - stretch_wid: the stretch factor perpendicular to the turtle's
            heading
          - stretch_len: the stretch factor in the direction of the
            turtle's heading
          - outline: the width of the shape's outline

        For example, shapesize(2, 1) makes the turtle twice as wide
        without changing its length. If only stretch_wid is given,
        stretch_len is set to the same value.

        Arguments:
            stretch_wid -- a positive number or None
            stretch_len -- a positive number or None
            outline -- a positive number or None

        Example (for a Turtle instance named turtle):
            >>> turtle.shapesize()
            (1.0, 1.0, 1)
            >>> turtle.resizemode("user")
            >>> turtle.shapesize(5, 5, 12)
            >>> turtle.shapesize()
            (5, 5, 12)
            >>> turtle.shapesize(outline=8)
            >>> turtle.shapesize()
            (5, 5, 8)
        """
        if stretch_wid is stretch_len is outline is None:
            stretch_wid, stretch_len = self._stretchfactor
            return stretch_wid, stretch_len, self._outlinewidth
        if stretch_wid == 0 or stretch_len == 0:
            raise TurtleGraphicsError("stretch_wid/stretch_len must not be zero")
        if stretch_wid is not None:
            if stretch_len is None:
                stretchfactor = stretch_wid, stretch_wid
            else:
                stretchfactor = stretch_wid, stretch_len
        elif stretch_len is not None:
            stretchfactor = self._stretchfactor[0], stretch_len
        else:
            stretchfactor = self._stretchfactor
        if outline is None:
            outline = self._outlinewidth
        self.pen(resizemode="user",
                 stretchfactor=stretchfactor, outline=outline)

    def shearfactor(self, shear=None):
        """Set or return the current shearfactor.

        Optional argument: shear -- number, tangent of the shear angle

        Shear the turtleshape according to the given shearfactor shear,
        which is the tangent of the shear angle. DO NOT change the
        turtle's heading (direction of movement).
        If shear is not given: return the current shearfactor, i. e. the
        tangent of the shear angle, by which lines parallel to the
        heading of the turtle are sheared.

        Examples (for a Turtle instance named turtle):
        >>> turtle.shape("circle")
        >>> turtle.shapesize(5,2)
        >>> turtle.shearfactor(0.5)
        >>> turtle.shearfactor()
        >>> 0.5
        """
        if shear is None:
            return self._shearfactor
        self.pen(resizemode="user", shearfactor=shear)

    def tiltangle(self, angle=None):
        """Set or return the current tilt-angle.

        Optional argument: angle -- number

        Rotate the turtleshape to point in the direction specified by angle,
        regardless of its current tilt-angle. DO NOT change the turtle's
        heading (direction of movement).
        If angle is not given: return the current tilt-angle, i. e. the angle
        between the orientation of the turtleshape and the heading of the
        turtle (its direction of movement).

        Examples (for a Turtle instance named turtle):
        >>> turtle.shape("circle")
        >>> turtle.shapesize(5, 2)
        >>> turtle.tiltangle()
        0.0
        >>> turtle.tiltangle(45)
        >>> turtle.tiltangle()
        45.0
        >>> turtle.stamp()
        >>> turtle.fd(50)
        >>> turtle.tiltangle(-45)
        >>> turtle.tiltangle()
        315.0
        >>> turtle.stamp()
        >>> turtle.fd(50)
        """
        if angle is None:
            tilt = -math.degrees(self._tilt) * self._angleOrient
            return (tilt / self._degreesPerAU) % self._fullcircle
        else:
            tilt = -angle * self._degreesPerAU * self._angleOrient
            tilt = math.radians(tilt) % math.tau
            self.pen(resizemode="user", tilt=tilt)

    def tilt(self, angle):
        """Rotate the turtleshape by angle.

        Argument:
        angle - a number

        Rotate the turtleshape by angle from its current tilt-angle,
        but do NOT change the turtle's heading (direction of movement).

        Examples (for a Turtle instance named turtle):
        >>> turtle.shape("circle")
        >>> turtle.shapesize(5,2)
        >>> turtle.tilt(30)
        >>> turtle.fd(50)
        >>> turtle.tilt(30)
        >>> turtle.fd(50)
        """
        self.tiltangle(angle + self.tiltangle())

    def shapetransform(self, t11=None, t12=None, t21=None, t22=None):
        """Set or return the current transformation matrix of the turtle shape.

        Optional arguments: t11, t12, t21, t22 -- numbers.

        If none of the matrix elements are given, return the transformation
        matrix.
        Otherwise set the given elements and transform the turtleshape
        according to the matrix consisting of first row t11, t12 and
        second row t21, 22.
        Modify stretchfactor, shearfactor and tiltangle according to the
        given matrix.

        Examples (for a Turtle instance named turtle):
        >>> turtle.shape("square")
        >>> turtle.shapesize(4,2)
        >>> turtle.shearfactor(-0.5)
        >>> turtle.shapetransform()
        (4.0, -1.0, -0.0, 2.0)
        """
        if t11 is t12 is t21 is t22 is None:
            return self._shapetrafo
        m11, m12, m21, m22 = self._shapetrafo
        if t11 is not None: m11 = t11
        if t12 is not None: m12 = t12
        if t21 is not None: m21 = t21
        if t22 is not None: m22 = t22
        if t11 * t22 - t12 * t21 == 0:
            raise TurtleGraphicsError("Bad shape transform matrix: must not be singular")
        self._shapetrafo = (m11, m12, m21, m22)
        alfa = math.atan2(-m21, m11) % math.tau
        sa, ca = math.sin(alfa), math.cos(alfa)
        a11, a12, a21, a22 = (ca*m11 - sa*m21, ca*m12 - sa*m22,
                              sa*m11 + ca*m21, sa*m12 + ca*m22)
        self._stretchfactor = a11, a22
        self._shearfactor = a12/a22
        self._tilt = alfa
        self.pen(resizemode="user")


    def _polytrafo(self, poly):
        """Computes transformed polygon shapes from a shape
        according to current position and heading.
        """
        screen = self.screen
        p0, p1 = self._position
        e0, e1 = self._orient
        e = Vec2D(e0, e1 * screen.yscale / screen.xscale)
        e0, e1 = (1.0 / abs(e)) * e
        return [(p0+(e1*x+e0*y)/screen.xscale, p1+(-e0*x+e1*y)/screen.yscale)
                                                           for (x, y) in poly]

    def get_shapepoly(self):
        """Return the current shape polygon as tuple of coordinate pairs.

        No argument.

        Examples (for a Turtle instance named turtle):
        >>> turtle.shape("square")
        >>> turtle.shapetransform(4, -1, 0, 2)
        >>> turtle.get_shapepoly()
        ((50, -20), (30, 20), (-50, 20), (-30, -20))

        """
        shape = self.screen._shapes[self.turtle.shapeIndex]
        if shape._type == "polygon":
            return self._getshapepoly(shape._data, shape._type == "compound")
        # else return None

    def _getshapepoly(self, polygon, compound=False):
        """Calculate transformed shape polygon according to resizemode
        and shapetransform.
        """
        if self._resizemode == "user" or compound:
            t11, t12, t21, t22 = self._shapetrafo
        elif self._resizemode == "auto":
            l = max(1, self._pensize/5.0)
            t11, t12, t21, t22 = l, 0, 0, l
        elif self._resizemode == "noresize":
            return polygon
        return tuple((t11*x + t12*y, t21*x + t22*y) for (x, y) in polygon)

    def _drawturtle(self):
        """Manages the correct rendering of the turtle with respect to
        its shape, resizemode, stretch and tilt etc."""
        screen = self.screen
        shape = screen._shapes[self.turtle.shapeIndex]
        ttype = shape._type
        titem = self.turtle._item
        if self._shown and screen._updatecounter == 0 and screen._tracing > 0:
            self._hidden_from_screen = False
            tshape = shape._data
            if ttype == "polygon":
                if self._resizemode == "noresize": w = 1
                elif self._resizemode == "auto": w = self._pensize
                else: w =self._outlinewidth
                shape = self._polytrafo(self._getshapepoly(tshape))
                fc, oc = self._fillcolor, self._pencolor
                screen._drawpoly(titem, shape, fill=fc, outline=oc,
                                                      width=w, top=True)
            elif ttype == "image":
                screen._drawimage(titem, self._position, tshape)
            elif ttype == "compound":
                for item, (poly, fc, oc) in zip(titem, tshape):
                    poly = self._polytrafo(self._getshapepoly(poly, True))
                    screen._drawpoly(item, poly, fill=self._cc(fc),
                                     outline=self._cc(oc), width=self._outlinewidth, top=True)
        else:
            if self._hidden_from_screen:
                return
            if ttype == "polygon":
                screen._drawpoly(titem, ((0, 0), (0, 0), (0, 0)), "", "")
            elif ttype == "image":
                screen._drawimage(titem, self._position,
                                          screen._shapes["blank"]._data)
            elif ttype == "compound":
                for item in titem:
                    screen._drawpoly(item, ((0, 0), (0, 0), (0, 0)), "", "")
            self._hidden_from_screen = True

##############################  stamp stuff  ###############################

    def stamp(self):
        """Stamp a copy of the turtleshape onto the canvas and return its id.

        No argument.

        Stamp a copy of the turtle shape onto the canvas at the current
        turtle position. Return a stamp_id for that stamp, which can be
        used to delete it by calling clearstamp(stamp_id).

        Example (for a Turtle instance named turtle):
        >>> turtle.color("blue")
        >>> turtle.stamp()
        13
        >>> turtle.fd(50)
        """
        screen = self.screen
        shape = screen._shapes[self.turtle.shapeIndex]
        ttype = shape._type
        tshape = shape._data
        if ttype == "polygon":
            stitem = screen._createpoly()
            if self._resizemode == "noresize": w = 1
            elif self._resizemode == "auto": w = self._pensize
            else: w =self._outlinewidth
            shape = self._polytrafo(self._getshapepoly(tshape))
            fc, oc = self._fillcolor, self._pencolor
            screen._drawpoly(stitem, shape, fill=fc, outline=oc,
                                                  width=w, top=True)
        elif ttype == "image":
            stitem = screen._createimage("")
            screen._drawimage(stitem, self._position, tshape)
        elif ttype == "compound":
            stitem = []
            for element in tshape:
                item = screen._createpoly()
                stitem.append(item)
            stitem = tuple(stitem)
            for item, (poly, fc, oc) in zip(stitem, tshape):
                poly = self._polytrafo(self._getshapepoly(poly, True))
                screen._drawpoly(item, poly, fill=self._cc(fc),
                                 outline=self._cc(oc), width=self._outlinewidth, top=True)
        self.stampItems.append(stitem)
        if self.undobuffer:
            self.undobuffer.push(("stamp", stitem))
        return stitem

    def _clearstamp(self, stampid):
        """Does the work for clearstamp() and clearstamps()."""
        if stampid in self.stampItems:
            if isinstance(stampid, tuple):
                for subitem in stampid:
                    self.screen._delete(subitem)
            else:
                self.screen._delete(stampid)
            self.stampItems.remove(stampid)
        # Delete stampitem from undobuffer if necessary
        # if clearstamp is called directly.
        if self.undobuffer:
            self.undobuffer.remove(("stamp", stampid))

    def clearstamp(self, stampid):
        """Delete stamp with given stampid

        Argument:
        stampid - an integer, must be return value of previous stamp() call.

        Example (for a Turtle instance named turtle):
        >>> turtle.color("blue")
        >>> astamp = turtle.stamp()
        >>> turtle.fd(50)
        >>> turtle.clearstamp(astamp)
        """
        self._clearstamp(stampid)
        self._update()

    def clearstamps(self, n=None):
        """Delete all or first/last n of turtle's stamps.

        Optional argument:
        n -- an integer

        If n is None, delete all of pen's stamps,
        else if n > 0 delete first n stamps
        else if n < 0 delete last n stamps.

        Example (for a Turtle instance named turtle):
        >>> for i in range(8):
        ...     turtle.stamp(); turtle.fd(30)
        ...
        >>> turtle.clearstamps(2)
        >>> turtle.clearstamps(-2)
        >>> turtle.clearstamps()
        """
        if n is None:
            toDelete = self.stampItems[:]
        elif n >= 0:
            toDelete = self.stampItems[:n]
        else:
            toDelete = self.stampItems[n:]
        for item in toDelete:
            self._clearstamp(item)
        self._update()

    def _goto(self, end):
        """Move the pen to the point end, thereby drawing a line
        if pen is down. All other methods for turtle movement depend
        on this one.
        """
        ## Version with undo-stuff
        go_modes = ( self._drawing,
                     self._pencolor,
                     self._pensize,
                     isinstance(self._fillpath, list))
        screen = self.screen
        undo_entry = ("go", self._position, end, go_modes,
                      (self.currentLineItem,
                      self.currentLine[:],
                      screen._pointlist(self.currentLineItem),
                      self.items[:])
                      )
        if self.undobuffer:
            self.undobuffer.push(undo_entry)
        start = self._position
        if self._speed and screen._tracing == 1:
            diff = (end-start)
            diffsq = (diff[0]*screen.xscale)**2 + (diff[1]*screen.yscale)**2
            nhops = 1+int((diffsq**0.5)/(3*(1.1**self._speed)*self._speed))
            delta = diff * (1.0/nhops)
            for n in range(1, nhops):
                if n == 1:
                    top = True
                else:
                    top = False
                self._position = start + delta * n
                if self._drawing:
                    screen._drawline(self.drawingLineItem,
                                     (start, self._position),
                                     self._pencolor, self._pensize, top)
                self._update()
            if self._drawing:
                screen._drawline(self.drawingLineItem, ((0, 0), (0, 0)),
                                               fill="", width=self._pensize)
        # Turtle now at end,
        if self._drawing: # now update currentLine
            self.currentLine.append(end)
        if isinstance(self._fillpath, list):
            self._fillpath.append(end)
        ######    vererbung!!!!!!!!!!!!!!!!!!!!!!
        self._position = end
        if self._creatingPoly:
            self._poly.append(end)
        if len(self.currentLine) > 42: # 42! answer to the ultimate question
                                       # of life, the universe and everything
            self._newLine()
        self._update() #count=True)

    def _undogoto(self, entry):
        """Reverse a _goto(). Used for undo()."""
        old, new, go_modes, coodata = entry
        drawing, pc, ps, filling = go_modes
        cLI, cL, pl, items = coodata
        screen = self.screen
        if abs(self._position - new) > 0.5:
            print ("undogoto: HALLO-DA-STIMMT-WAS-NICHT!")
        # restore former situation
        self.currentLineItem = cLI
        self.currentLine = cL

        if pl == [(0, 0), (0, 0)]:
            usepc = ""
        else:
            usepc = pc
        screen._drawline(cLI, pl, fill=usepc, width=ps)

        todelete = [i for i in self.items if (i not in items) and
                                       (screen._type(i) == "line")]
        for i in todelete:
            screen._delete(i)
            self.items.remove(i)

        start = old
        if self._speed and screen._tracing == 1:
            diff = old - new
            diffsq = (diff[0]*screen.xscale)**2 + (diff[1]*screen.yscale)**2
            nhops = 1+int((diffsq**0.5)/(3*(1.1**self._speed)*self._speed))
            delta = diff * (1.0/nhops)
            for n in range(1, nhops):
                if n == 1:
                    top = True
                else:
                    top = False
                self._position = new + delta * n
                if drawing:
                    screen._drawline(self.drawingLineItem,
                                     (start, self._position),
                                     pc, ps, top)
                self._update()
            if drawing:
                screen._drawline(self.drawingLineItem, ((0, 0), (0, 0)),
                                               fill="", width=ps)
        # Turtle now at position old,
        self._position = old
        ##  if undo is done during creating a polygon, the last vertex
        ##  will be deleted. if the polygon is entirely deleted,
        ##  creatingPoly will be set to False.
        ##  Polygons created before the last one will not be affected by undo()
        if self._creatingPoly:
            if len(self._poly) > 0:
                self._poly.pop()
            if self._poly == []:
                self._creatingPoly = False
                self._poly = None
        if filling:
            if self._fillpath == []:
                self._fillpath = None
                print("Unwahrscheinlich in _undogoto!")
            elif self._fillpath is not None:
                self._fillpath.pop()
        self._update() #count=True)

    def _rotate(self, angle):
        """Turns pen clockwise by angle."""
        if self.undobuffer:
            self.undobuffer.push(("rot", angle, self._degreesPerAU))
        angle *= self._degreesPerAU
        neworient = self._orient.rotate(angle)
        tracing = self.screen._tracing
        if tracing == 1 and self._speed > 0:
            anglevel = 3.0 * self._speed
            steps = 1 + int(abs(angle)/anglevel)
            delta = 1.0*angle/steps
            for _ in range(steps):
                self._orient = self._orient.rotate(delta)
                self._update()
        self._orient = neworient
        self._update()

    def _newLine(self, usePos=True):
        """Closes the current line item and starts a new one.

        If the current line becomes too long, animation performance (via _drawline)
        can slow down considerably.
        """
        if len(self.currentLine) > 1:
            self.screen._drawline(self.currentLineItem, self.currentLine,
                                      self._pencolor, self._pensize)
            self.currentLineItem = self.screen._createline()
            self.items.append(self.currentLineItem)
        else:
            self.screen._drawline(self.currentLineItem, top=True)
        self.currentLine = []
        if usePos:
            self.currentLine = [self._position]

    def filling(self):
        """Return True if the turtle is filling, False otherwise.

        Example (for a Turtle instance named turtle):
            >>> turtle.begin_fill()
            >>> if turtle.filling():
            ...     turtle.pensize(5)
            ... else:
            ...     turtle.pensize(3)
        """
        return isinstance(self._fillpath, list)

    @contextmanager
    def fill(self):
        """A context manager for filling a shape.

        Implicitly ensures the code block is wrapped with
        begin_fill() and end_fill().

        Example (for a Turtle instance named turtle):
        >>> turtle.color("black", "red")
        >>> with turtle.fill():
        ...     turtle.circle(60)
        """
        self.begin_fill()
        try:
            yield
        finally:
            self.end_fill()

    def begin_fill(self):
        """Called just before drawing a shape to be filled.

        No argument.

        Example (for a Turtle instance named turtle):
        >>> turtle.color("black", "red")
        >>> turtle.begin_fill()
        >>> turtle.circle(60)
        >>> turtle.end_fill()
        """
        if not self.filling():
            self._fillitem = self.screen._createpoly()
            self.items.append(self._fillitem)
        self._fillpath = [self._position]
        self._newLine()
        if self.undobuffer:
            self.undobuffer.push(("beginfill", self._fillitem))
        self._update()

    def end_fill(self):
        """Fill the shape drawn after the call begin_fill().

        No argument.

        Example (for a Turtle instance named turtle):
        >>> turtle.color("black", "red")
        >>> turtle.begin_fill()
        >>> turtle.circle(60)
        >>> turtle.end_fill()
        """
        if self.filling():
            if len(self._fillpath) > 2:
                self.screen._drawpoly(self._fillitem, self._fillpath,
                                      fill=self._fillcolor)
                if self.undobuffer:
                    self.undobuffer.push(("dofill", self._fillitem))
            self._fillitem = self._fillpath = None
            self._update()

    def dot(self, size=None, *color):
        """Draw a circular dot with diameter size, using color.

        If size is not given, the larger of pensize + 4 and 2 * pensize is
        used. If color is not given, the current pencolor is used.

        Arguments:
            size -- a positive integer or None
            color -- a colorstring or a numeric color tuple

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.dot()
            >>> turtle.fd(50); turtle.dot(20, "blue"); turtle.fd(50)
        """
        if not color:
            if isinstance(size, (str, tuple)):
                color = self._colorstr(size)
                size = self._pensize + max(self._pensize, 4)
            else:
                color = self._pencolor
                if not size:
                    size = self._pensize + max(self._pensize, 4)
        else:
            if size is None:
                size = self._pensize + max(self._pensize, 4)
            color = self._colorstr(color)
        # If screen were to gain a dot function, see GH #104218.
        pen = self.pen()
        with self._undo_sequence():
            try:
                if self.resizemode() == 'auto':
                    self.ht()
                self.pendown()
                self.pensize(size)
                self.pencolor(color)
                self.forward(0)
            finally:
                self.pen(pen)

    def _write(self, txt, align, font):
        """Performs the writing for write()
        """
        item, end = self.screen._write(self._position, txt, align, font,
                                                          self._pencolor)
        self._update()
        self.items.append(item)
        if self.undobuffer:
            self.undobuffer.push(("wri", item))
        return end

    def write(self, arg, move=False, align="left", font=("Arial", 8, "normal")):
        """Write text at the current turtle position.

        Arguments:
        arg -- info, which is to be written to the TurtleScreen
        move (optional) -- True/False
        align (optional) -- one of the strings "left", "center" or right"
        font (optional) -- a triple (fontname, fontsize, fonttype)

        Write text - the string representation of arg - at the current
        turtle position according to align ("left", "center" or right")
        and with the given font.
        If move is True, the pen is moved to the bottom-right corner
        of the text. By default, move is False.

        Example (for a Turtle instance named turtle):
        >>> turtle.write('Home = ', True, align="center")
        >>> turtle.write((0,0), True)
        """
        with self._undo_sequence():
            end = self._write(str(arg), align.lower(), font)
            if move:
                x, y = self.pos()
                self.setpos(end, y)

    @contextmanager
    def poly(self):
        """A context manager for recording the vertices of a polygon.

        Implicitly ensures that the code block is wrapped with
        begin_poly() and end_poly()

        Example (for a Turtle instance named turtle) where we create a
        triangle as the polygon and move the turtle 100 steps forward:
        >>> with turtle.poly():
        ...     for side in range(3)
        ...         turtle.forward(50)
        ...         turtle.right(60)
        >>> turtle.forward(100)
        """
        self.begin_poly()
        try:
            yield
        finally:
            self.end_poly()

    def begin_poly(self):
        """Start recording the vertices of a polygon.

        The current turtle position is the first vertex of the polygon.
        """
        self._poly = [self._position]
        self._creatingPoly = True

    def end_poly(self):
        """Stop recording the vertices of a polygon.

        The current turtle position is the last vertex of the polygon.
        This will be connected with the first vertex.
        """
        self._creatingPoly = False

    def get_poly(self):
        """Return the last recorded polygon.

        Example (for a Turtle instance named turtle):
            >>> turtle.home()
            >>> turtle.begin_poly()
            >>> turtle.fd(100)
            >>> turtle.left(20)
            >>> turtle.fd(30)
            >>> turtle.left(60)
            >>> turtle.fd(50)
            >>> turtle.end_poly()
            >>> p = turtle.get_poly()
            >>> register_shape("myFavouriteShape", p)
        """
        # Check if there are any poly?
        if self._poly is not None:
            return tuple(self._poly)

    def getscreen(self):
        """Return the TurtleScreen object the turtle is drawing on.

        So TurtleScreen-methods can be called for that object.

        Example (for a Turtle instance named turtle):
            >>> ts = turtle.getscreen()
            >>> ts
            <turtle.TurtleScreen object at ...>
            >>> ts.bgcolor("pink")
        """
        return self.screen

    def getturtle(self):
        """Return the Turtle object itself.

        Aliases: getturtle | getpen

        Call getturtle() to get the turtle used by functions such as
        forward() and left().

        Example:
            >>> pet = getturtle()
            >>> pet.fd(50)
            >>> pet
            <turtle.Turtle object at 0x...>
        """
        return self

    getpen = getturtle


    ################################################################
    ### screen oriented methods recurring to methods of TurtleScreen
    ################################################################

    def _delay(self, delay=None):
        """Set the delay which determines the speed of turtle animation."""
        return self.screen.delay(delay)

    def onclick(self, fun, btn=1, add=None):
        """Bind fun to mouse-click events on this turtle.

        fun is called with the coordinates of the clicked point on the
        canvas. If fun is None, existing bindings are removed. btn is the
        number of the mouse button and defaults to 1, the left mouse
        button. If add is True, a new binding is added, otherwise it
        replaces a former binding.

        Arguments:
            fun -- a function with two arguments or None
            btn -- an integer
            add -- a boolean or None

        Example for the anonymous turtle, that is, the procedural way:
            >>> def turn(x, y):
            ...     left(180)
            ...
            >>> onclick(turn)  # Now clicking into the turtle will turn it.
            >>> onclick(None)  # event-binding will be removed
        """
        self.screen._onclick(self.turtle._item, fun, btn, add)
        self._update()

    def onrelease(self, fun, btn=1, add=None):
        """Bind fun to mouse-button-release event on this turtle on canvas.

        Arguments:
        fun -- a function with two arguments, to which will be assigned
                the coordinates of the clicked point on the canvas.
        btn --  number of the mouse-button defaults to 1 (left mouse button).

        Example (for a MyTurtle instance named joe):
        >>> class MyTurtle(Turtle):
        ...     def glow(self,x,y):
        ...             self.fillcolor("red")
        ...     def unglow(self,x,y):
        ...             self.fillcolor("")
        ...
        >>> joe = MyTurtle()
        >>> joe.onclick(joe.glow)
        >>> joe.onrelease(joe.unglow)

        Clicking on joe turns fillcolor red, unclicking turns it to
        transparent.
        """
        self.screen._onrelease(self.turtle._item, fun, btn, add)
        self._update()

    def ondrag(self, fun, btn=1, add=None):
        """Bind fun to mouse-move event on this turtle on canvas.

        Arguments:
        fun -- a function with two arguments, to which will be assigned
               the coordinates of the clicked point on the canvas.
        btn -- number of the mouse-button defaults to 1 (left mouse button).

        Every sequence of mouse-move-events on a turtle is preceded by a
        mouse-click event on that turtle.

        Example (for a Turtle instance named turtle):
        >>> turtle.ondrag(turtle.goto)

        Subsequently clicking and dragging a Turtle will move it
        across the screen thereby producing handdrawings (if pen is
        down).
        """
        self.screen._ondrag(self.turtle._item, fun, btn, add)


    def _undo(self, action, data):
        """Does the main part of the work for undo()."""
        if self.undobuffer is None:
            return
        if action == "rot":
            angle, degPAU = data
            self._rotate(-angle*degPAU/self._degreesPerAU)
            dummy = self.undobuffer.pop()
        elif action == "stamp":
            stitem = data[0]
            self.clearstamp(stitem)
        elif action == "go":
            self._undogoto(data)
        elif action == "teleport":
            self._position = data[0]
            self._update()
        elif action in ["wri", "dot"]:
            item = data[0]
            self.screen._delete(item)
            self.items.remove(item)
        elif action == "dofill":
            item = data[0]
            self.screen._drawpoly(item, ((0, 0),(0, 0),(0, 0)),
                                  fill="", outline="")
        elif action == "beginfill":
            item = data[0]
            self._fillitem = self._fillpath = None
            if item in self.items:
                self.screen._delete(item)
                self.items.remove(item)
        elif action == "pen":
            TPen.pen(self, data[0])
            self.undobuffer.pop()

    def undo(self):
        """undo (repeatedly) the last turtle action.

        No argument.

        undo (repeatedly) the last turtle action.
        Number of available undo actions is determined by the size of
        the undobuffer.

        Example (for a Turtle instance named turtle):
        >>> for i in range(4):
        ...     turtle.fd(50); turtle.lt(80)
        ...
        >>> for i in range(8):
        ...     turtle.undo()
        ...
        """
        if self.undobuffer is None:
            return
        item = self.undobuffer.pop()
        action = item[0]
        data = item[1:]
        if action == "seq":
            while data:
                item = data.pop()
                self._undo(item[0], item[1:])
        else:
            self._undo(action, data)

    turtlesize = shapesize

RawPen = RawTurtle

###  Screen - Singleton  ########################

def Screen():
    """Return the single screen object.

    If it does not exist yet, create it. Otherwise return the existing one.
    """
    if Turtle._screen is None:
        Turtle._screen = _Screen()
    return Turtle._screen

class _Screen(TurtleScreen):

    _root = None
    _canvas = None
    _title = _CFG["title"]

    def __init__(self):
        if _Screen._root is None:
            _Screen._root = self._root = _Root()
            self._root.title(_Screen._title)
            self._root.ondestroy(self._destroy)
        if _Screen._canvas is None:
            width = _CFG["width"]
            height = _CFG["height"]
            canvwidth = _CFG["canvwidth"]
            canvheight = _CFG["canvheight"]
            leftright = _CFG["leftright"]
            topbottom = _CFG["topbottom"]
            self._root.setupcanvas(width, height, canvwidth, canvheight)
            _Screen._canvas = self._root._getcanvas()
            TurtleScreen.__init__(self, _Screen._canvas)
            self.setup(width, height, leftright, topbottom)

    def setup(self, width=_CFG["width"], height=_CFG["height"],
              startx=_CFG["leftright"], starty=_CFG["topbottom"]):
        """ Set the size and position of the main window.

        Arguments:
        width: as integer a size in pixels, as float a fraction of the screen.
          Default is 50% of screen.
        height: as integer the height in pixels, as float a fraction of the
          screen. Default is 75% of screen.
        startx: if positive, starting position in pixels from the left
          edge of the screen, if negative from the right edge
          Default, startx=None is to center window horizontally.
        starty: if positive, starting position in pixels from the top
          edge of the screen, if negative from the bottom edge
          Default, starty=None is to center window vertically.

        Examples (for a Screen instance named screen):
        >>> screen.setup (width=200, height=200, startx=0, starty=0)

        sets window to 200x200 pixels, in upper left of screen

        >>> screen.setup(width=.75, height=0.5, startx=None, starty=None)

        sets window to 75% of screen by 50% of screen and centers
        """
        if not hasattr(self._root, "set_geometry"):
            return
        sw = self._root.win_width()
        sh = self._root.win_height()
        if isinstance(width, float) and 0 <= width <= 1:
            width = sw*width
        if startx is None:
            startx = (sw - width) / 2
        if isinstance(height, float) and 0 <= height <= 1:
            height = sh*height
        if starty is None:
            starty = (sh - height) / 2
        self._root.set_geometry(width, height, startx, starty)
        self.update()

    def title(self, titlestring):
        """Set the title of the turtle window to titlestring.

        The title is shown in the title bar of the turtle graphics window.
        This is a method of the Screen class. It is not available for
        TurtleScreen objects.

        Argument:
            titlestring -- a string

        Example (for a Screen instance named screen):
            >>> screen.title("Welcome to the turtle zoo!")
        """
        if _Screen._root is not None:
            _Screen._root.title(titlestring)
        _Screen._title = titlestring

    def _destroy(self):
        root = self._root
        if root is _Screen._root:
            Turtle._pen = None
            Turtle._screen = None
            _Screen._root = None
            _Screen._canvas = None
        TurtleScreen._RUNNING = False
        root.destroy()

    def bye(self):
        """Close the turtle graphics window."""
        self._destroy()

    def exitonclick(self):
        """Go into mainloop until the mouse is clicked.

        No arguments.

        Bind bye() method to mouseclick on TurtleScreen.
        If "using_IDLE" - value in configuration dictionary is False
        (default value), enter mainloop.
        If IDLE with -n switch (no subprocess) is used, this value should be
        set to True in turtle.cfg. In this case IDLE's mainloop
        is active also for the client script.

        This is a method of the Screen-class and not available for
        TurtleScreen instances.

        Example (for a Screen instance named screen):
        >>> screen.exitonclick()

        """
        def exitGracefully(x, y):
            """Screen.bye() with two dummy-parameters"""
            self.bye()
        self.onclick(exitGracefully)
        if _CFG["using_IDLE"]:
            return
        try:
            mainloop()
        except AttributeError:
            exit(0)

class Turtle(RawTurtle):
    """RawTurtle auto-creating (scrolled) canvas.

    When a Turtle object is created or a function derived from some
    Turtle method is called a TurtleScreen object is automatically created.
    """
    _pen = None
    _screen = None

    def __init__(self,
                 shape=_CFG["shape"],
                 undobuffersize=_CFG["undobuffersize"],
                 visible=_CFG["visible"]):
        if Turtle._screen is None:
            Turtle._screen = Screen()
        RawTurtle.__init__(self, Turtle._screen,
                           shape=shape,
                           undobuffersize=undobuffersize,
                           visible=visible)

Pen = Turtle

def write_docstringdict(filename="turtle_docstringdict"):
    """Create and write docstring-dictionary to file.

    Optional argument:
    filename -- a string, used as filename
                default value is turtle_docstringdict

    Has to be called explicitly, (not used by the turtle-graphics classes)
    The docstring dictionary will be written to the Python script <filename>.py
    It is intended to serve as a template for translation of the docstrings
    into different languages.
    """
    docsdict = {}

    for methodname in _tg_screen_functions:
        key = "_Screen."+methodname
        docsdict[key] = eval(key).__doc__
    for methodname in _tg_turtle_functions:
        key = "Turtle."+methodname
        docsdict[key] = eval(key).__doc__

    with open("%s.py" % filename,"w") as f:
        keys = sorted(x for x in docsdict
                      if x.split('.')[1] not in _alias_list)
        f.write('docsdict = {\n\n')
        for key in keys[:-1]:
            f.write('%s :\n' % repr(key))
            f.write('        """%s\n""",\n\n' % docsdict[key])
        key = keys[-1]
        f.write('%s :\n' % repr(key))
        f.write('        """%s\n"""\n\n' % docsdict[key])
        f.write("}\n")
        f.close()

def read_docstrings(lang):
    """Read in docstrings from a language-specific docstring dictionary.

    Transfer docstrings, translated to lang, from a dictionary-file
    to the methods of classes Screen and Turtle and - in revised form -
    to the corresponding functions.
    """
    modname = "turtle_docstringdict_%(language)s" % {'language':lang.lower()}
    module = __import__(modname)
    docsdict = module.docsdict
    for key in docsdict:
        try:
#            eval(key).im_func.__doc__ = docsdict[key]
            eval(key).__doc__ = docsdict[key]
        except Exception:
            print("Bad docstring-entry: %s" % key)

_LANGUAGE = _CFG["language"]

try:
    if _LANGUAGE != "english":
        read_docstrings(_LANGUAGE)
except ImportError:
    print("Cannot find docsdict for", _LANGUAGE)
except Exception:
    print ("Unknown Error when trying to import %s-docstring-dictionary" %
                                                                  _LANGUAGE)


def getmethparlist(ob):
    """Get strings describing the arguments for the given object

    Returns a pair of strings representing function parameter lists
    including parenthesis.  The first string is suitable for use in
    function definition and the second is suitable for use in function
    call.  The "self" parameter is not included.
    """
    orig_sig = inspect.signature(ob)
    # bit of a hack for methods - turn it into a function
    # but we drop the "self" param.
    # Try and build one for Python defined functions
    func_sig = orig_sig.replace(
        parameters=list(orig_sig.parameters.values())[1:],
    )

    call_args = []
    for param in func_sig.parameters.values():
        match param.kind:
            case (
                inspect.Parameter.POSITIONAL_ONLY
                | inspect.Parameter.POSITIONAL_OR_KEYWORD
            ):
                call_args.append(param.name)
            case inspect.Parameter.VAR_POSITIONAL:
                call_args.append(f'*{param.name}')
            case inspect.Parameter.KEYWORD_ONLY:
                call_args.append(f'{param.name}={param.name}')
            case inspect.Parameter.VAR_KEYWORD:
                call_args.append(f'**{param.name}')
            case _:
                raise RuntimeError('Unsupported parameter kind', param.kind)
    call_text = f'({', '.join(call_args)})'

    return str(func_sig), call_text

def _turtle_docrevise(docstr):
    """To reduce docstrings from the RawTurtle class for functions."""
    import re
    if docstr is None:
        return None
    turtlename = _CFG["exampleturtle"]
    newdocstr = docstr.replace("%s." % turtlename,"")
    parexp = re.compile(r' \(.+ %s\):' % turtlename)
    newdocstr = parexp.sub(":", newdocstr)
    return newdocstr

def _screen_docrevise(docstr):
    """To reduce docstrings from the TurtleScreen class for functions."""
    import re
    if docstr is None:
        return None
    screenname = _CFG["examplescreen"]
    newdocstr = docstr.replace("%s." % screenname,"")
    parexp = re.compile(r' \(.+ %s\):' % screenname)
    newdocstr = parexp.sub(":", newdocstr)
    return newdocstr

## The following mechanism makes all methods of RawTurtle and Turtle available
## as functions. So we can enhance, change, add, delete methods to these
## classes and do not need to change anything here.

__func_body = """\
def {name}{paramslist}:
    if {obj} is None:
        if not TurtleScreen._RUNNING:
            TurtleScreen._RUNNING = True
            raise Terminator
        {obj} = {init}
    try:
        return {obj}.{name}{argslist}
    except _VkError:
        if not TurtleScreen._RUNNING:
            TurtleScreen._RUNNING = True
            raise Terminator
        raise
"""

def _make_global_funcs(functions, cls, obj, init, docrevise):
    for methodname in functions:
        method = getattr(cls, methodname)
        pl1, pl2 = getmethparlist(method)
        if pl1 == "":
            print(">>>>>>", pl1, pl2)
            continue
        defstr = __func_body.format(obj=obj, init=init, name=methodname,
                                    paramslist=pl1, argslist=pl2)
        exec(defstr, globals())
        globals()[methodname].__doc__ = docrevise(method.__doc__)

_make_global_funcs(_tg_screen_functions, _Screen,
                   'Turtle._screen', 'Screen()', _screen_docrevise)
_make_global_funcs(_tg_turtle_functions, Turtle,
                   'Turtle._pen', 'Turtle()', _turtle_docrevise)


done = mainloop

if __name__ == "__main__":
    def switchpen():
        if isdown():
            pu()
        else:
            pd()

    def demo1():
        """Demo of old turtle.py - module"""
        reset()
        tracer(True)
        up()
        backward(100)
        down()
        # draw 3 squares; the last filled
        width(3)
        for i in range(3):
            if i == 2:
                begin_fill()
            for _ in range(4):
                forward(20)
                left(90)
            if i == 2:
                color("maroon")
                end_fill()
            up()
            forward(30)
            down()
        width(1)
        color("black")
        # move out of the way
        tracer(False)
        up()
        right(90)
        forward(100)
        right(90)
        forward(100)
        right(180)
        down()
        # some text
        write("startstart", 1)
        write("start", 1)
        color("red")
        # staircase
        for i in range(5):
            forward(20)
            left(90)
            forward(20)
            right(90)
        # filled staircase
        tracer(True)
        begin_fill()
        for i in range(5):
            forward(20)
            left(90)
            forward(20)
            right(90)
        end_fill()
        # more text

    def demo2():
        """Demo of some new features."""
        speed(1)
        st()
        pensize(3)
        setheading(towards(0, 0))
        radius = distance(0, 0)/2.0
        rt(90)
        for _ in range(18):
            switchpen()
            circle(radius, 10)
        write("wait a moment...")
        while undobufferentries():
            undo()
        reset()
        lt(90)
        colormode(255)
        laenge = 10
        pencolor("green")
        pensize(3)
        lt(180)
        for i in range(-2, 16):
            if i > 0:
                begin_fill()
                fillcolor(255-15*i, 0, 15*i)
            for _ in range(3):
                fd(laenge)
                lt(120)
            end_fill()
            laenge += 10
            lt(15)
            speed((speed()+1)%12)
        #end_fill()

        lt(120)
        pu()
        fd(70)
        rt(30)
        pd()
        color("red","yellow")
        speed(0)
        begin_fill()
        for _ in range(4):
            circle(50, 90)
            rt(90)
            fd(30)
            rt(90)
        end_fill()
        lt(90)
        pu()
        fd(30)
        pd()
        shape("turtle")

        tri = getturtle()
        tri.resizemode("auto")
        turtle = Turtle()
        turtle.resizemode("auto")
        turtle.shape("turtle")
        turtle.reset()
        turtle.left(90)
        turtle.speed(0)
        turtle.up()
        turtle.goto(280, 40)
        turtle.lt(30)
        turtle.down()
        turtle.speed(6)
        turtle.color("blue","orange")
        turtle.pensize(2)
        tri.speed(6)
        setheading(towards(turtle))
        count = 1
        while tri.distance(turtle) > 4:
            turtle.fd(3.5)
            turtle.lt(0.6)
            tri.setheading(tri.towards(turtle))
            tri.fd(4)
            if count % 20 == 0:
                turtle.stamp()
                tri.stamp()
                switchpen()
            count += 1
        tri.write("CAUGHT! ", font=("Arial", 16, "bold"), align="right")
        tri.pencolor("black")
        tri.pencolor("red")

        def baba(xdummy, ydummy):
            clearscreen()
            bye()

        time.sleep(2)

        while undobufferentries():
            tri.undo()
            turtle.undo()
        tri.fd(50)
        tri.write("  Click me!", font = ("Courier", 12, "bold") )
        tri.onclick(baba, 1)

    demo1()
    demo2()
    exitonclick()
