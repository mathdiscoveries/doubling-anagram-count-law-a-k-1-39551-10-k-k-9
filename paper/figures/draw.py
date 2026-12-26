"""Draw the three print figures from the computed values."""

# Standard Library
import json
from fractions import Fraction
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm
from matplotlib.patches import FancyBboxPatch

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE.parent / 'numbers.json').read_text())['values']
INK, TEAL, GOLD = '#142F48', '#007977', '#BC501E'
PALE, RULE = '#EAF5F3', '#CBD9DF'
plt.rcParams.update({'font.size': 9, 'text.color': INK, 'axes.labelcolor': INK,
                     'xtick.color': INK, 'ytick.color': INK,
                     'axes.edgecolor': RULE, 'axes.spines.top': False,
                     'axes.spines.right': False, 'axes.linewidth': .7})


def raw(key):
    return DATA[key]['raw']


def save(fig, name):
    fig.canvas.draw()
    for obj in [*fig.texts, *(t for ax in fig.axes for t in ax.texts)]:
        if obj.get_visible() and obj.get_text():
            box = obj.get_window_extent()
            if box.width and not all(fig.bbox.contains(*p)
                                     for p in box.get_points()):
                raise ValueError(obj.get_text())
    fig.savefig(HERE / (name + '.png'), dpi=300)
    plt.close(fig)


def banner():
    fig = plt.figure(figsize=(6.51, 1.83), dpi=300)
    for x, heading in [(.16, 'A   Decimal doubling'), (.48, 'B   Same digits'),
                       (.815, 'C   Scaled count')]:
        fig.text(x, .88, heading, weight='bold', ha='center', fontsize=10)
    n, twice = raw('first'), raw('firstDouble')
    for j, (x, y) in enumerate(zip(n, twice)):
        xpos = .036 + .049*j
        fig.text(xpos, .61, x, ha='center', fontsize=14, weight='bold')
        fig.text(xpos, .35, y, ha='center', fontsize=14, color=TEAL,
                 weight='bold')
        fig.text(xpos, .50, str(int(j+1 < len(n) and int(n[j+1]) >= 5)),
                 color=GOLD, ha='center')
        x0 = .36 + .046*j
        x1 = .36 + .046*twice.index(x)
        fig.add_artist(plt.Line2D([x0, x1], [.625, .355],
                                 transform=fig.transFigure,
                                 color=TEAL if j % 2 else GOLD, lw=1.4))
        fig.text(x0, .66, x, ha='center', weight='bold')
        fig.text(x1, .25, x, ha='center', weight='bold')
    fig.text(.16, .15, 'Incoming carry', color=GOLD, ha='center')
    fig.text(.48, .075, 'Each digit used once', ha='center')
    ax = fig.add_axes([.702, .25, .27, .54])
    k = np.arange(1, int(raw('cutoff')) + 1)
    y = [float(raw(f'scaled.{j}')) for j in k]
    c = float(raw('constant'))
    ax.axhline(c, color=GOLD, ls='--', lw=1)
    ax.text(1, c*.78, f'$C$ ≈ {c:.4f}', color=GOLD)
    ax.plot(k, y, '.-', color=TEAL, ms=6)
    ax.set(xticks=k[1::2], yticks=[0, 1], ylim=(-.08, c*1.08))
    fig.text(.83, .035, r'Length $k$', ha='center')
    save(fig, 'hero_doubling_anagram_banner')


def architecture():
    fig = plt.figure(figsize=(6.5, 2.24), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.axis('off')

    def box(x, y, title, line, shade=PALE):
        rect = FancyBboxPatch((x - .10, y - .093), .20, .186,
                              boxstyle='round,pad=.006,rounding_size=.019',
                              fc=shade, ec='none')
        ax.add_patch(rect)
        ax.text(x, y + .041, title, weight='bold', ha='center', va='center')
        ax.text(x, y - .044, line, ha='center', va='center', fontsize=8.5)

    def link(x, y, u, v):
        # Measure the gap normal to the source edge, even on steep links.
        if x == u:
            y += .01
        else:
            x += .0035
        ax.annotate('', (u, v), (x, y),
                    arrowprops=dict(arrowstyle='->', color=TEAL, lw=1.1,
                                    shrinkA=0, shrinkB=1.5))

    box(.11, .865, 'Leading digit', r'$1,2,3,4\ \to\ 2/5$')
    box(.11, .50, 'Chain', 'Two carries')
    box(.11, .135, 'Digits', 'Nine differences')
    link(.11, .234, .11, .401)
    link(.216, .865, .261, .865)
    link(.216, .135, .261, .135)
    for y, offset in [(.81, .065), (.62, .025), (.375, -.025), (.19, -.065)]:
        link(.216, .50 + offset, .261, y)

    box(.367, .865, 'Fourier', 'Zero coefficient')
    box(.367, .62, 'Decay', 'Global bound')
    box(.367, .375, 'Local', 'Quadratic term')
    box(.367, .135, 'Gauss', 'Exact pivots')
    box(.645, .50, 'Main', 'Integrate limit')
    link(.473, .865, .615, .599)
    link(.473, .62, .539, .55)
    link(.473, .375, .539, .45)
    link(.473, .135, .615, .401)

    box(.89, .50, 'Theorem 1', 'Law and bounds', '#FCEEDF')
    box(.89, .135, 'Theorem 2', 'Determinant', '#FCEEDF')
    link(.751, .50, .784, .50)
    link(.473, .135, .784, .135)
    save(fig, 'proof_architecture')


def diagnostics():
    fig = plt.figure(figsize=(6.5, 2.67), dpi=300)
    ax = fig.add_axes([.065, .18, .31, .71])
    rows = [raw(f'sigma.{i}').split() for i in range(len(raw('sigma.0').split()))]
    mat = np.array([[float(Fraction(x)) for x in row] for row in rows])
    colors = LinearSegmentedColormap.from_list('signed', [GOLD, '#FAFAFA', TEAL])
    img = ax.imshow(mat, norm=TwoSlopeNorm(0), cmap=colors)
    idx = np.arange(len(mat))
    ax.set(xticks=idx, yticks=idx, xlabel='Digit $j$', ylabel='Digit $i$')
    ax.tick_params(length=0, pad=3)
    fig.colorbar(img, cax=fig.add_axes([.398, .195, .019, .68]))
    fig.text(.065, .93, r'A   Long-run covariance $\Sigma_{ij}$', weight='bold')
    fig.text(.56, .93, 'B   Sampled spectral radii', weight='bold')
    ax = fig.add_axes([.603, .19, .37, .68])
    n = int(raw('intervals'))
    u = np.arange(n+1) / n
    values = np.array([raw(f'radii.{i}').split() for i in range(n+1)], float)
    ax.fill_between(u, values.min(1), values.max(1), color='#D5ECE9')
    for y in values.T:
        ax.plot(u, y, lw=.8, color='#60969B')
    ax.plot(u, values.max(1), color=TEAL, lw=1.7)
    ax.plot(u, values.min(1), color=GOLD, lw=1.7)
    ax.set(xlim=(0, 1), xlabel=r'$u$  with  $t=\pi u\,e_j$')
    ax.grid(axis='y', color=RULE, lw=.5)
    ax.text(.95, .88, 'Maximum', ha='right', transform=ax.transAxes, color=TEAL)
    ax.text(.05, .06, 'Minimum', transform=ax.transAxes, color=GOLD)
    ax.text(.97, .46, 'Middle', ha='right', va='center', fontsize=8,
            transform=ax.transAxes, color=INK)
    save(fig, 'covariance_and_asymptotics')


if __name__ == '__main__':
    banner()
    architecture()
    diagnostics()
