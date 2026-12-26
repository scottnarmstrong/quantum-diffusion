# Figures

[Overview](../README.md)

The pictures are simulations and sketches. They show what the objects of the paper look like, and they are not evidence for the theorems: the simulations have 2 or 4 orbitals at each site, while the theorems need a very large number.

**The model** ([`model.py`](src/model.py)). One sample of the random matrix $H$ on a periodic box, as a sparse matrix. The evolution $e^{-itH}\psi$ is computed with Chebyshev polynomials. There is no approximation in the dynamics except rounding. For the evolution, the boxes have side 44 or 56, and the times are so short that the particle does not reach the boundary with a noticeable probability.

**The spreading** ([`spread.py`](src/spread.py)). One particle which starts in one orbital, with $\kappa=1/12$ in five samples and with $\kappa=0.0015$ in one sample. For such a weak coupling, relative to $1/M$, localization is expected.

**The diffusion constant of one energy** ([`energies.py`](src/energies.py)). The starting state is filtered by a Gaussian function of the energy with standard deviation 0.15. The constant is the growth of the mean square displacement between the times 30 and 90, divided by six times the difference of the times. The bars show two standard errors over 12 samples; most of them are smaller than the dots.

| Picture | Program | |
|---|---|---|
| `particle.gif` | [`animate.py`](src/animate.py) | one particle, for a strong and a weak coupling |
| `displacement.svg` | [`displacement.py`](src/displacement.py) | the mean square displacement |
| `energy.svg` | [`energy.py`](src/energy.py) | the diffusion constant at nine energies |
| `speckle.png` | [`speckle.py`](src/speckle.py) | the position at one time, and the limit law |
| `resonances.png` | [`resonances.py`](src/resonances.py) | the resolvent at the sites of one layer |
| `returns.svg` | [`returns.py`](src/returns.py) | the noise in two and three dimensions; an exact computation for the walk |
| `gluing.svg` | [`gluing.py`](src/gluing.py) | cutting a slope, with and without folding |
| `induction.svg`, `proof-map.svg`, `repair.svg` | [`tikz/`](src/tikz) | drawn with TikZ |

```bash
cd src                                  # needs numpy, scipy, matplotlib and Pillow
mkdir -p data
python3 spread.py; python3 energies.py  # the simulations: a few minutes
for p in displacement energy returns gluing; do python3 $p.py ../$p.svg; done
for p in speckle resonances; do python3 $p.py ../$p.png; done
python3 animate.py ../particle.gif
```
