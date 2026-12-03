#!/usr/bin/env python3
"""Vector illustrations of the limiting residue and the unperturbed lens."""

from math import ceil, floor
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent / "figures"
INK = "#1c3745"
GRAY = "#555555"
META = {"Creator": "figures.py", "CreationDate": None, "ModDate": None}
plt.rcParams.update({
    "font.family": "STIXGeneral", "mathtext.fontset": "stix",
    "font.size": 10, "axes.titlesize": 11, "axes.labelsize": 11,
    "xtick.labelsize": 9, "ytick.labelsize": 9,
    "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.65,
    "xtick.major.width": 0.65, "ytick.major.width": 0.65, "pdf.fonttype": 42,
})


def arrow(ax, start, end, color=INK, head_size=10):
    ax.annotate("", xy=end, xytext=start,
                arrowprops={"arrowstyle": "-|>", "lw": 1.0, "color": color,
                            "mutation_scale": head_size, "shrinkA": 0, "shrinkB": 0})


def limiting_phase(theta, gamma, ell, first):
    """Invert the exact cotangent relation on the indicated passage."""
    total = 5*gamma.real + 3*gamma.imag/np.tan(theta)
    right = (total + np.sqrt(total**2 - 16))/2
    v = 4/right if first else right
    v_min, v_max = (1, 2) if first else (3, 4)
    assert np.all((v_min < v) & (v < v_max))
    U = (4 - gamma*v)/(1 - gamma*v)
    assert np.max(np.abs(np.angle(U) - theta)) < 5e-12
    beta = -np.angle(1 - gamma*v)
    return (ell*theta + beta)/np.pi - 0.25


def phase_figure():
    n, q = 2, 12
    a = 1/(1024*(q+1))
    gamma = (1 + 1j*a)/(1 - 1j*a)
    eta = np.pi/(16*(q+1))
    lo, hi = np.pi/2+eta, np.pi-eta
    theta = np.linspace(lo, hi, 801)
    fig, panels = plt.subplots(1, 2, figsize=(6.12, 2.39), sharey=True)
    fig.subplots_adjust(left=0.079, right=0.982, top=0.85, bottom=0.235, wspace=0.15)
    counts = []
    for column, (ax, first) in enumerate(zip(panels, (True, False))):
        for height in np.arange(5.5, 13, 1):
            ax.axhline(height, lw=0.6, color="0.80", zorder=0)
        for j in range(1, n+1):
            ell = q-j+1
            phase = limiting_phase(theta, gamma, ell, first)
            assert np.all(np.diff(phase) > 0)  # as a function of theta on either passage
            color = INK if j == 1 else GRAY
            style = "-" if j == 1 else (0, (4, 2.7))
            fill = color if j == 1 else "white"
            ax.plot(theta/np.pi, phase, color=color, ls=style, lw=1.25)
            levels = np.arange(ceil(phase[0]-0.5), floor(phase[-1]-0.5)+1) + 0.5
            counts.append(len(levels))
            for level in levels:
                # The increasing branch in theta has exactly one crossing of this level.
                left, right = lo, hi
                for _ in range(54):
                    mid = (left+right)/2
                    if limiting_phase(mid, gamma, ell, first) < level:
                        left = mid
                    else:
                        right = mid
                angle = (left+right)/2
                assert abs(limiting_phase(angle, gamma, ell, first)-level) < 2e-11
                ax.plot(angle/np.pi, level, "o", color=color, mfc=fill,
                        ms=4.2, mew=0.85, zorder=3)
        ax.set_title("First passage" if first else "Second passage", loc="left", pad=4)
        ax.set(xlim=(0.485, 1.015) if first else (1.015, 0.485),
               ylim=(5.45, 13.0), xticks=[0.5, 0.75, 1.0], yticks=[6, 8, 10, 12],
               xticklabels=[r"$1/2$", r"$3/4$", r"$1$"], xlabel=r"$\theta/\pi$")
        if column == 0:
            ax.set_ylabel(r"$\psi/\pi$")
    assert counts == [7, 6, 6, 6]  # ordered by passage, then by window
    fig.savefig(OUT/"phase.pdf", metadata=META)
    plt.close(fig)


def normalized_teardrop(x, K):
    w = (x*x-1)*(0.25+1j*K*x)
    return 4*w.real, w.imag/K


def oval(angle, h):
    """Both graph branches for m=2, with regular sampling at the two tips."""
    root = 2*np.sqrt(h)
    radius = np.sqrt(1-root)
    x = radius*np.sin(angle)
    discriminant_root = radius*np.cos(angle)*np.sqrt(1+root-x*x)
    mid = (x*x-1)/2
    return x, mid-discriminant_root/2, mid+discriminant_root/2


def geometry_figure():
    fig, (complex_plane, lens) = plt.subplots(1, 2, figsize=(6.18, 2.22))
    fig.subplots_adjust(left=0.085, right=0.989, top=0.856, bottom=0.225, wspace=0.37)
    x = np.linspace(-1, 1, 1001)
    K = 16*(12+1)
    u, v = normalized_teardrop(x, K)
    assert np.max(abs(v*v-u*u*(1+u))) < 2e-15
    assert (u[0], v[0]) == (u[-1], v[-1]) == (0, 0)
    complex_plane.plot(u, v, color=INK, lw=1.5)
    for center in (-0.78, 0.67):
        arrow(complex_plane, normalized_teardrop(center-0.028, K),
              normalized_teardrop(center+0.028, K), head_size=12)
    complex_plane.plot([0, 0], [-0.445, 0.432], ls=(0, (3, 2)), color=GRAY, lw=1.0)
    arrow(complex_plane, (0, 0.32), (0, 0.455), GRAY)
    complex_plane.plot(0, 0, "o", ms=3, color=INK)
    complex_plane.annotate("tip", xy=(0, 0), xytext=(5, 5), textcoords="offset points",
                           fontsize=9, color=INK)
    complex_plane.set(xlim=(-1.08, 0.12), ylim=(-0.47, 0.47),
                      xticks=[-1, -0.5, 0], yticks=[-0.4, 0, 0.4],
                      xlabel=r"$4\,\mathrm{Re}\,w$", ylabel=r"$\mathrm{Im}\,w/K$")
    complex_plane.set_title("Auxiliary complex plane", loc="left", pad=4)

    lens.plot(x, x*x-1, color=INK, lw=1.5)
    lens.plot([-1, 1], [0, 0], color=INK, lw=1.35)
    # The positive boundary orientation follows the polynomial edge to the right.
    x_left, x_right = -0.71, -0.59
    arrow(lens, (x_left, x_left**2-1), (x_right, x_right**2-1))
    lens.text(-1.03, -0.82, r"$y=g(x)$", fontsize=9, color=INK)
    lens.text(0.48, 0.04, r"$y=0$", fontsize=9, color=INK)
    angle = np.linspace(-np.pi/2, np.pi/2, 501)
    for h in (1/25, 3/25):
        t, lower, upper = oval(angle, h)
        for branch in (lower, upper):
            assert np.max(abs((t*t-1)*branch-branch**2-h)) < 2e-15
        lens.plot(np.r_[t, t[::-1]], np.r_[lower, upper[::-1]], color=GRAY, lw=0.95)
    # A short arrow on the lower branch points toward increasing x.
    t, lower, _ = oval(np.array([0.44, 0.57]), 1/25)
    arrow(lens, (t[0], lower[0]), (t[1], lower[1]), GRAY)
    lens.plot([0, 0], [-1, -0.5], ls=(0, (1, 2)), color=INK, lw=1.05)
    lens.text(-0.16, -0.77, r"$\Sigma$", color=INK)
    lens.plot(0, -0.5, "o", color=INK, ms=4.3)
    lens.plot([-1, 1], [0, 0], "x", color="black", ms=6.4, mew=1.35, clip_on=False)
    lens.set(xlim=(-1.13, 1.13), ylim=(-1.09, 0.2), xticks=[-1, 0, 1],
             yticks=[-1, -0.5, 0], xlabel=r"$x$", ylabel=r"$y$")
    lens.set_aspect("equal", adjustable="box")
    lens.set_title("Physical period annulus", loc="left", pad=4)
    fig.savefig(OUT/"geometry.pdf", metadata=META)
    plt.close(fig)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    phase_figure()
    geometry_figure()
