import Posture.Simplex.Sites

/-!
# Sanity checks for the definitions

These checks evaluate the definitions, so that a statement about a wrong object cannot pass
silently.

* `Posture.sites` has the size given by (2.2), `N = C(k+n-1, n-1) - C(k-1, n-1)`.
* It agrees with the numerical package `posture`: the table below is the length of
  `posture.core.monomials.allowed_sites(n, k)` for `n = 3, …, 6` and `k = 1, …, 6`.
-/

set_option linter.hashCommand false

open Posture

/-- The number of allowed sites, computed from the definition. -/
def siteCount (n k : ℕ) : ℕ := (sites (Fin n) k).card

/-- The number of allowed sites, from (2.2). -/
def siteCountFormula (n k : ℕ) : ℕ := (k + n - 1).choose (n - 1) - (k - 1).choose (n - 1)

/-- `(n, k, N)` from `len(posture.core.monomials.allowed_sites(n, k))`. -/
def postureSiteCounts : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 3), (3, 2, 6), (3, 3, 9), (3, 4, 12), (3, 5, 15), (3, 6, 18),
   (4, 1, 4), (4, 2, 10), (4, 3, 20), (4, 4, 34), (4, 5, 52), (4, 6, 74),
   (5, 1, 5), (5, 2, 15), (5, 3, 35), (5, 4, 70), (5, 5, 125), (5, 6, 205),
   (6, 1, 6), (6, 2, 21), (6, 3, 56), (6, 4, 126), (6, 5, 252), (6, 6, 461)]

#guard postureSiteCounts.all fun (n, k, N) ↦ siteCount n k == N

#guard postureSiteCounts.all fun (n, k, N) ↦ siteCountFormula n k == N
