#!/usr/bin/env python3
"""Vector plots of the contour, unperturbed lens, and limiting moving roots."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent / "figures"
INK = "#203c4b"
GRAY = "#606060"
META = {"Creator": "figures.py", "CreationDate": None, "ModDate": None}
plt.rcParams.update({
    "font.family": "STIXGeneral", "mathtext.fontset": "stix",
    "font.size": 10, "axes.titlesize": 11, "axes.labelsize": 11,
    "xtick.labelsize": 9, "ytick.labelsize": 9,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.65,
    "xtick.major.width": 0.65, "ytick.major.width": 0.65, "pdf.fonttype": 42,
})


def arrow(ax, start, end, color=INK):
    ax.annotate("", xy=end, xytext=start,
                arrowprops={"arrowstyle": "-|>", "lw": 1.15, "color": color,
                            "mutation_scale": 10.5, "shrinkA": 0, "shrinkB": 0})


def teardrop(x):
    """Coordinates (Re(w)/K, 4 Im(w)) with the contour oriented by increasing x."""
    return x*(x*x-1), 1-x*x


def oval(angle, h):
    """Branches of (x^2-1)y-y^2=h sampled regularly at both turning points."""
    root = 2*np.sqrt(h)
    radius = np.sqrt(1-root)
    x = radius*np.sin(angle)
    gap = radius*np.cos(angle)*np.sqrt(1+root-x*x)
    mid = (x*x-1)/2
    return x, mid-gap/2, mid+gap/2


def geometry_figure():
    fig, (plane, lens) = plt.subplots(1, 2, figsize=(6.25, 2.42))
    fig.subplots_adjust(left=.089, right=.978, top=.85, bottom=.225, wspace=.42)
    x = np.linspace(-1, 1, 1001)
    u, v = teardrop(x)
    assert np.max(abs(u*u-v*v*(1-v))) < 2e-15
    assert (u[0], v[0]) == (u[-1], v[-1]) == (0, 0)
    assert np.sum(u[:-1]*np.diff(v)-v[:-1]*np.diff(u)) > 0
    # In the plotted units the sector is |u| < v/2 and 0 < v < 1/4.
    height = .25
    assert .5**2 < 1-height
    plane.fill([0, -height/2, height/2], [0, height, height],
               facecolor=".80", edgecolor=".48", linewidth=.55)
    plane.plot(u, v, color=INK, lw=1.5)
    for at in (-.72, .67):
        arrow(plane, teardrop(at-.03), teardrop(at+.03))
    plane.axhline(0, ls=(0, (4, 2)), color=GRAY, lw=.95)
    arrow(plane, (.27, 0), (.44, 0), GRAY)
    plane.text(.21, .045, "real axis", color=GRAY, fontsize=9)
    plane.set(xlim=(-.49, .49), ylim=(-.11, 1.13), xticks=[-.4, 0, .4],
              yticks=[0, .5, 1], xlabel=r"$\mathrm{Re}\, w/K$", ylabel=r"$4\,\mathrm{Im}\,w$")
    plane.set_title("Auxiliary complex plane", loc="left", pad=5)
    lens.plot(x, x*x-1, color=INK, lw=1.45)
    lens.plot([-1, 1], [0, 0], color=INK, lw=1.35)
    arrow(lens, (-.72, .72**2-1), (-.59, .59**2-1))
    arrow(lens, (.55, 0), (.33, 0))
    angle = np.linspace(-np.pi/2, np.pi/2, 501)
    for h in (1/25, 3/25):
        t, lower, upper = oval(angle, h)
        for branch in (lower, upper):
            assert np.max(abs((t*t-1)*branch-branch*branch-h)) < 2e-15
        lens.plot(np.r_[t, t[::-1]], np.r_[lower, upper[::-1]], color=GRAY, lw=.95)
    t, lower, _ = oval(np.array([.44, .57]), 1/25)
    arrow(lens, (t[0], lower[0]), (t[1], lower[1]), GRAY)
    lens.plot(0, -.5, "o", color=INK, ms=4.2)
    lens.plot([-1, 1], [0, 0], "x", color="black", ms=6.3, mew=1.3)
    lens.set(xlim=(-1.13, 1.13), ylim=(-1.1, .16), xticks=[-1, 0, 1],
             yticks=[-1, -.5, 0], xlabel=r"$x$", ylabel=r"$y$")
    lens.set_aspect("equal", adjustable="box")
    lens.set_title("Physical period annulus", loc="left", pad=5)
    fig.savefig(OUT/"geometry.pdf", metadata=META)
    plt.close(fig)


def crossings_figure():
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.12, 2.12))
    fig.subplots_adjust(left=.09, right=.98, top=.83, bottom=.23, wspace=.43)
    # Draw one representative nodal ray. The same construction applies at
    # every phase (2*l-1)*pi/(2*a) of the order-a readout.
    angle = np.pi/4
    cotangent = 1/np.tan(angle)
    for ax, pole in ((left, False), (right, True)):
        ax.axhline(0, color=".7", lw=.65)
        ax.axvline(0, color=".7", lw=.65)
        if pole:
            # Finite parameters only. The two ends tend to the origin.
            phi = np.linspace(np.pi-.027, .027, 1001)
            inputs = 1/np.tan(phi)
            path = 1/(inputs-1j)
            mark = 1/(cotangent-1j)
            assert np.max(abs(abs(path-.5j)-.5)) < 5e-15
            assert np.all(np.diff(inputs) > 0) and np.all(abs(path) > 0)
            arrow_points = 1/(np.array([-.68, -.46])-1j)
            ax.set(xlim=(-.73, .73), ylim=(-.09, 1.15), xticks=[-.5, 0, .5],
                   yticks=[0, .5, 1])
            ax.set_title("Near a pole", loc="left", pad=5)
        else:
            path = -np.linspace(-2.15, 2.15, 251)+1j
            zero_input = -cotangent
            mark = -zero_input+1j
            arrow_points = -np.array([.25, .76])+1j
            ax.set(xlim=(-2.3, 2.3), ylim=(-.14, 1.36), xticks=[-2, 0, 2], yticks=[0, 1])
            ax.set_title("Near a zero", loc="left", pad=5)
        ax.set_aspect("equal", adjustable="box")
        ax.plot(path.real, path.imag, color=INK, lw=1.45)
        assert abs(np.angle(mark)-angle) < 1e-14 and abs((mark**2).real) < 1e-14
        ray_end = 1.23*mark
        ax.plot([0, ray_end.real], [0, ray_end.imag], ls=(0, (3, 2)),
                color=GRAY, lw=.9)
        ax.plot(mark.real, mark.imag, "o", mfc="white", mec=INK, mew=1.05, ms=5)
        a, b = arrow_points
        arrow(ax, (a.real, a.imag), (b.real, b.imag))
        ax.set_xlabel(r"$\mathrm{Re}\,\zeta$")
        ax.set_ylabel(r"$\mathrm{Im}\,\zeta$")
    fig.canvas.draw()
    for ax in (left, right):
        o, ex, ey = ax.transData.transform([(0, 0), (1, 0), (0, 1)])
        assert np.isclose(np.linalg.norm(ex-o), np.linalg.norm(ey-o))
    fig.savefig(OUT/"crossings.pdf", metadata=META)
    plt.close(fig)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    geometry_figure()
    crossings_figure()
