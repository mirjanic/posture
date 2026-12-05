"""Shared jaxtyping array aliases for the package.

These aliases document the shapes and dtypes of the numpy arrays passed
between the core geometry layer and the solver.  They are plain jaxtyping
annotations over ``np.ndarray`` and carry no runtime checking by themselves.
"""

from __future__ import annotations

import numpy as np
from jaxtyping import Float, Int

__all__ = [
    "MatrixF",
    "SitesI",
    "ThetaF",
    "VectorF",
    "WeightsF",
]

# (N, n) integer lattice sites alpha on d(k Sigma_{n-1})
SitesI = Int[np.ndarray, "N n"]
# (N,) per-site weights f
WeightsF = Float[np.ndarray, "N"]
# (M,) per-orbit weights theta
ThetaF = Float[np.ndarray, "M"]
# (m,) generic real vector
VectorF = Float[np.ndarray, "m"]
# (m, d) generic real matrix, e.g. H-polytope normals or chart covectors
MatrixF = Float[np.ndarray, "m d"]
