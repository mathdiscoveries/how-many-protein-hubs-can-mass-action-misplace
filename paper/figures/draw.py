"""Draw the page-one graphic: a four-hub example and the threshold map."""
from __future__ import annotations

from math import isqrt
from pathlib import Path
import sys

import matplotlib
matplotlib.use('Agg')
from matplotlib.colors import LinearSegmentedColormap
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from compute import Fraction, step17  # noqa: E402

INK, SOFT, GRID = '#191919', '#666666', '#e7e7e7'
BLUE, ORANGE = '#257de0', '#f47230'


def style(ax):
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        ax.spines[side].set_color('#c2c2c2')
    ax.tick_params(colors=SOFT, labelsize=8, length=3)


def example(ax):
    predicted, exact = step17(2, Fraction(1, 10), Fraction(1, 10**6))
    names = ['free', 'partners with\n2 sites', 'partners with\n3 sites']
    pos = np.arange(3)
    for shift, data, color, label in ((-0.19, predicted, BLUE, 'mass action'),
                                      (0.19, exact, ORANGE, 'exact mean')):
        heights = [float(v) for v in data]
        ax.bar(pos + shift, heights, 0.35, color=color, label=label, zorder=3)
        for x, h in zip(pos + shift, heights):
            ax.text(x, h + 0.08, f'{h:.1f}', ha='center', color=INK,
                    fontsize=8)
    ax.set_xticks(pos, names)
    ax.set_ylim(0, 5.3)
    ax.set_yticks(range(5))
    ax.set_ylabel('hubs', color=SOFT, fontsize=8.5)
    ax.grid(axis='y', color=GRID, lw=0.6, zorder=0)
    ax.legend(frameon=False, fontsize=8, loc='upper left', labelcolor=INK,
              ncols=2)
    ax.set_title('(a) Four hubs, two copies of each partner', fontsize=9,
                 color=INK, loc='left')
    style(ax)


def threshold(ax, fig):
    hubs = np.unique(np.logspace(1, 6, 420).astype(int))
    sites = np.unique(np.logspace(np.log10(2), 4, 420).astype(int))
    low = np.array([[min(isqrt(int(m)), int(r) - 1)**2 / m for m in hubs]
                    for r in sites])
    ramp = LinearSegmentedColormap.from_list(
        'ramp', ['#ffffff', '#9dc8f7', '#257de0', '#0e3d7e'])
    mesh = ax.pcolormesh(hubs, sites, low, cmap=ramp, vmin=0, vmax=1,
                         shading='nearest', rasterized=True)
    line = np.array([10, 10**6])
    ax.plot(line, np.sqrt(line), color=ORANGE, lw=2)
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.text(1.6e4, 1.3e3, 'some system misplaces\nnearly all hubs',
            color='#ffffff', fontsize=8.5, ha='center')
    ax.text(9e4, 6, 'this lower bound\nis small', color=INK,
            fontsize=8.5, ha='center')
    ax.annotate(r'$r=\sqrt{M}$', (2.2e2, 14.8), (22, 90), color='#ffffff',
                fontsize=9,
                arrowprops={'arrowstyle': '-', 'color': '#ffffff', 'lw': 0.8})
    ax.set_xlabel('number of hubs $M$', color=SOFT, fontsize=8.5)
    ax.set_ylabel('sites per partner $r$', color=SOFT, fontsize=8.5)
    ax.set_title('(b) Proved lower bound for the worst misplaced fraction',
                 fontsize=9, color=INK, loc='left')
    style(ax)
    bar = fig.colorbar(mesh, ax=ax, pad=0.02, ticks=[0, 0.5, 1])
    bar.ax.tick_params(labelsize=8, colors=SOFT, length=2)
    bar.outline.set_visible(False)


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    fig, (left, right) = plt.subplots(
        1, 2, figsize=(9.9, 2.15), dpi=300,
        gridspec_kw={'width_ratios': [1, 1.25], 'wspace': 0.22})
    example(left)
    threshold(right, fig)
    fig.savefig(HERE / 'hero_graphic.png', dpi=300, bbox_inches='tight',
                facecolor='white')


if __name__ == '__main__':
    main()
