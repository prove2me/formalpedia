-- Prove2me | solution 1 for BabelCode.plotkin_bound
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T20:19:21.17856+00:00
-- url     : https://prove2.me/submissions/9a1caf39-5257-4de0-a63e-8c89096364a9

-- Sol generated from Shared/BabelCodeasanovelmathematicalstructure/SalvagedBest.lean
import Mathlib
import Definitions.hex_ca.hex_71.Def_Shared_BabelCodeasanovelmathematicalstructure_SalvagedBest
import Theorems.hex_4f.hex_17.Thm_BabelCode_column_disagreement_bound
import Theorems.hex_1f.hex_0a.Thm_BabelCode_sum_hammingDist_lower
/-
# Babel codes: Plotkin bound, Lawvere diagonal, and sphere packing

The "Volume" of the Library of Babel with alphabet size `A` and page length `L`
is the Hamming space `Fin L → Fin A`.  A *Babel code* of minimum distance `d` is
a set of volumes pairwise at Hamming distance at least `d`.

This file was recovered from a fragment whose supporting definitions
(`Volume`, `IsBabelCode`, `hammingBall`, and the column-disagreement counting
lemma) were missing.  They are supplied here and every statement is proved
from scratch, with no `sorry` and no appeal to `native_decide`.
-/

open Function

open BabelCode




/-! ## Column counting

The engine of the Plotkin bound: in a single coordinate `j`, the number of
*ordered pairs of codewords agreeing at `j`* is `∑ₐ nₐ²` where `nₐ` counts the
codewords carrying the symbol `a` in position `j`.  Cauchy–Schwarz then bounds
the number of disagreeing pairs. -/




/-- Total pairwise Hamming distance, decomposed column by column. -/
lemma sum_hammingDist_eq_sum_columns {A L : ℕ} (C : Finset (Volume A L)) :
    ∑ p ∈ C ×ˢ C, hammingDist p.1 p.2
      = ∑ j : Fin L, ((C ×ˢ C).filter (fun p => p.1 j ≠ p.2 j)).card := by
  classical
  simp only [hammingDist, Finset.card_filter]
  rw [Finset.sum_comm]


/-! ## Theorem 1: the Plotkin bound

**PEGB**:
- **P**roof: double count the total pairwise Hamming distance of the code; the
  off-diagonal pairs force it to be at least `|C|(|C|-1)d`, while column-by-column
  Cauchy–Schwarz forces it to be at most `L|C|²(A-1)/A`.
- **E**xample: binary codes of length 6 and distance 4 have at most 4 codewords.
- **G**eneralization: the same double count gives the Plotkin bound over any
  alphabet, and equality forces equidistance.
- **B**oundary: the hypothesis `L(A-1) < dA` is essential; without it the bound
  is vacuous (and the natural subtraction would truncate).
-/




/-
**Generalization (stated)**: Plotkin bound with equality characterization.
    Equality holds iff C is an equidistant code (all pairs at exactly distance d).
-/


/-
**Generalization**: Lawvere for arbitrary finite types with |Y| ≥ 2.
-/



/-
**Hamming bound (sphere-packing)**: If balls of radius `t` around codewords
    are disjoint (which holds when min distance ≥ 2t+1), the number of
    codewords times the ball size cannot exceed the library size.
-/



/-!
## FUTURE DIRECTIONS

1. **Harper's vertex isoperimetric inequality**: Among all subsets of {0,1}^n of
   fixed size k, the initial segment in the simplicial order minimizes the vertex
   boundary. *Testable*: verify computationally for n ≤ 6 by exhaustive enumeration.

2. **Spectral gap of the Hamming graph**: The adjacency operator of H(L,A) has
   eigenvalues λ_k = L(A-1) - kA with multiplicity C(L,k)(A-1)^k. The spectral
   gap is A, independent of L. *Testable*: compute the 8×8 adjacency matrix of
   H(3,2) and verify eigenvalues are {3,1,1,1,-1,-1,-1,-3}.

3. **Plotkin bound equality characterization**: Equality in the Plotkin bound holds
   iff the code is equidistant. *Testable*: verify for all binary codes of length 6,
   distance 4 achieving |C| = 4 that all pairwise distances equal 4.

4. **Gilbert-Varshamov lower bound**: There exists a BabelCode with |C| ≥ A^L / V(L,d-1)
   where V is the Hamming ball volume. *Testable*: for A=2, L=7, d=3, verify a code
   of size ≥ 128/29 ≈ 4.4, i.e., size ≥ 5 exists (it does: the [7,4,3] Hamming code
   has 16 codewords).

5. **BabelCode lattice structure**: The set of all BabelCodes ordered by inclusion
   forms a lattice. The meet is intersection (with adjusted distance), the join
   requires recomputing minimum distance. *Testable*: enumerate all BabelCodes
   over {0,1}^3 and verify the lattice axioms.
-/
open BabelCode in
theorem solution{A L d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (hPlotkin : L * (A - 1) < d * A)
    (C : Finset (Volume A L)) (hC : IsBabelCode C d) :
    C.card * (d * A - L * (A - 1)) ≤ d * A := by
  classical
  set m := C.card with hm
  -- Upper bound on `A ·` (total pairwise distance), column by column.
  have hupper : A * ∑ p ∈ C ×ˢ C, hammingDist p.1 p.2 ≤ L * (m ^ 2 * (A - 1)) := by
    rw [sum_hammingDist_eq_sum_columns, Finset.mul_sum]
    calc ∑ j : Fin L, A * ((C ×ˢ C).filter (fun p => p.1 j ≠ p.2 j)).card
        ≤ ∑ _j : Fin L, m ^ 2 * (A - 1) :=
          Finset.sum_le_sum fun j _ => column_disagreement_bound j C
      _ = L * (m ^ 2 * (A - 1)) := by simp [Finset.sum_const, mul_comm]
  -- Lower bound.
  have hlower : A * (d * (m ^ 2 - m)) ≤ A * ∑ p ∈ C ×ˢ C, hammingDist p.1 p.2 :=
    Nat.mul_le_mul_left _ (sum_hammingDist_lower C hC)
  have hkey : (d * A) * (m ^ 2 - m) ≤ (L * (A - 1)) * m ^ 2 := by
    have h := le_trans hlower hupper
    calc (d * A) * (m ^ 2 - m) = A * (d * (m ^ 2 - m)) := by ring
      _ ≤ L * (m ^ 2 * (A - 1)) := h
      _ = (L * (A - 1)) * m ^ 2 := by ring
  -- Pure arithmetic finish.
  clear hupper hlower hC hd hA
  set X := d * A
  set Y := L * (A - 1)
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, X = Y + Z := ⟨X - Y, by omega⟩
  rw [hk] at hkey ⊢
  rw [hZ] at hkey ⊢
  have hsq : (k + 1) ^ 2 - (k + 1) = (k + 1) * k := by ring_nf; omega
  rw [hsq] at hkey
  have h2 : (Y + Z) * k ≤ Y * (k + 1) := by
    have hmul : (k + 1) * ((Y + Z) * k) ≤ (k + 1) * (Y * (k + 1)) := by
      calc (k + 1) * ((Y + Z) * k) = (Y + Z) * ((k + 1) * k) := by ring
        _ ≤ Y * (k + 1) ^ 2 := hkey
        _ = (k + 1) * (Y * (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hYZ : Y + Z - Y = Z := by omega
  rw [hYZ]
  nlinarith
