-- Prove2me | solution 1 for ToricCode.winding_ne_zero_of_not_boundary
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-17T13:51:19.584169+00:00
-- url     : https://prove2.me/submissions/c8db0bb7-5c71-47dc-83c2-ffc74a5189f9

-- Sol generated from Geometry/ToricCode/Distance.lean
import Mathlib
import Definitions.hex_18.hex_b4.Def_Geometry_ToricCode_Basic
import Definitions.hex_dc.hex_24.Def_Geometry_ToricCode_Distance
import Definitions.hex_22.hex_55.Def_Geometry_ToricCode_Homology
import Theorems.hex_43.hex_bb.Thm_ToricCode_boundaries_le_cycles
import Theorems.hex_f4.hex_25.Thm_ToricCode_finrank_boundaries
import Theorems.hex_0a.hex_5c.Thm_ToricCode_finrank_trivialWinding
import Theorems.hex_af.hex_ac.Thm_ToricCode_hWind_of_boundary
/-!
# The `Z`-distance of the `M × N` toric code is exactly `min M N`

This is the geometric heart of the development.  For the grid cellulation of the
torus `(ℤ/M) × (ℤ/N)` we prove

  `distance M N = min M N`,

i.e. the minimal Hamming weight of a cellular one-cycle that is not a boundary
is exactly the smaller of the two side lengths.  Together with
`ToricCode.toric_homologyRank` this establishes the parameters
`[[2MN, 2, min M N]]`, specialising to the classical `[[2L², 2, L]]` for the
square torus.

## Strategy

For each `i : ZMod M` the *column cut* consists of the `N` horizontal edges
`(false, (i, y))`.  The parity of a chain on this cut is `hWind z i`.  Dually
`vWind z j` is the parity on the *row cut* of vertical edges `(true, (x, j))`.

* `hWind_const` / `vWind_const`: for a cycle these parities do not depend on the
  cut.  (This is discrete Stokes: the difference of two neighbouring cut parities
  is the sum of the vertex boundary over a column.)
* `hWind_of_boundary` / `vWind_of_boundary`: they vanish on boundaries.
* `winding_ne_zero_of_not_boundary`: conversely, a cycle with both windings zero
  *is* a boundary.  This is proved by a dimension count: the winding map
  `cycles → 𝔽₂²` is onto, so its kernel has dimension `MN - 1`, which is exactly
  the dimension of the boundary space computed in `ToricCode.Homology`.
* Hence a logical operator has odd parity on each of the `M` pairwise disjoint
  column cuts, or on each of the `N` pairwise disjoint row cuts, so it uses at
  least `min M N` edges; and the two coordinate loops, of weights `M` and `N`,
  realise the bound.
-/

open Matrix

open ToricCode

variable (M N : ℕ) [NeZero M] [NeZero N]

/-! ### Winding parities -/



/-- Reindexing a sum over `ZMod K` by a translation. -/
lemma sum_shift {K : ℕ} [NeZero K] (f : ZMod K → F2) (a : ZMod K) :
    ∑ y : ZMod K, f (y - a) = ∑ y : ZMod K, f y :=
  Equiv.sum_comp (Equiv.subRight a) f






/-! ### Windings vanish on boundaries -/


lemma vWind_of_boundary (g : Face M N → F2) (j : ZMod N) :
    vWind M N (d2 M N *ᵥ g) j = 0 := by
  have hexp : ∀ x : ZMod M, (d2 M N *ᵥ g) (true, (x, j)) = g (x, j) + g (x - 1, j) := by
    intro x
    rw [d2_mulVec]
    simp
  rw [vWind, Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_add_distrib]
  have hs : (∑ x : ZMod M, g (x - 1, j)) = ∑ x : ZMod M, g (x, j) :=
    sum_shift (fun x => g (x, j)) 1
  rw [hs]
  have h2 : ∀ x : F2, x + x = 0 := by decide
  exact h2 _

/-! ### The winding map and its surjectivity -/














/-! ### The kernel of the winding map is exactly the boundary space -/



lemma boundaries_le_trivialWinding : boundaries M N ≤ trivialWinding M N := by
  rintro z ⟨g, rfl⟩
  have hz : (d2 M N).mulVecLin g ∈ cycles M N := boundaries_le_cycles M N ⟨g, rfl⟩
  refine ⟨⟨(d2 M N).mulVecLin g, hz⟩, ?_, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [phi, LinearMap.comp_apply, Submodule.subtype_apply, psi, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mulVecLin_apply]
  rw [hWind_of_boundary, vWind_of_boundary]
  rfl

/-- **A cycle with trivial winding is a boundary.**  Combined with
`hWind_of_boundary` this identifies the boundary space with the kernel of the
winding map — a purely dimension-theoretic argument. -/
theorem boundaries_eq_trivialWinding : boundaries M N = trivialWinding M N := by
  refine Submodule.eq_of_le_of_finrank_le (boundaries_le_trivialWinding M N) ?_
  rw [finrank_trivialWinding, finrank_boundaries]


/-! ### The distance -/















/-
-- !-- Lab Notes -- !--

Hypothesis (Hypothesizer).
  The previous cycle proved `distance = systole` abstractly and showed that the
  abstract homology rank cannot determine the distance.  The natural bold
  conjecture is that a genuine cellulation *does* determine it, and that the
  `M × N` torus grid realises exactly `[[2MN, 2, min M N]]`: a shortest
  noncontractible cellular loop should have to cross each of the `M` disjoint
  column cuts, or each of the `N` disjoint row cuts, an odd number of times.

Experiment (Experimenter).
  Before formalising, the square case was tested by exhaustive enumeration over
  all `2^(2L²)` binary one-chains, using the very definitions of this directory
  (`d1`, `d2`, `hammingNorm`).  Data (`min` = minimum weight of a cycle that is
  not a boundary):

    L = 1 :  #cycles =    4,  #boundaries =   1,  min = 1   (dual: min = 1)
    L = 2 :  #cycles =   32,  #boundaries =   8,  min = 2   (dual: min = 2)
    L = 3 :  #cycles = 1024,  #boundaries = 256,  min = 3   (dual: min = 3)

  These match the predicted `#cycles = 2^(L²+1)`, `#boundaries = 2^(L²-1)`,
  `min = L`, and the predicted equality of primal and dual spectra.  `L = 4`
  would require enumerating `2³²` chains and was not attempted; the general
  proof supersedes it.  The full logical weight spectra were also enumerated
  (`1,2` for `L=1`; `2,4,6` for `L=2`; `3,5,6,…,15,18` for `L=3`), refuting the
  stronger guess that all logical operators have weight `L`.

Analysis (Analyst).
  Two ingredients were needed and both survived formalisation.  (i) *Discrete
  Stokes*: summing the vertex boundary over a full column shows neighbouring cut
  parities agree, so a cycle has a well-defined pair of winding parities
  (`hWind_const`, `vWind_const`).  (ii) *A dimension count replaces an explicit
  potential function*: proving directly that a cycle with zero windings bounds
  would require constructing a face chain by integrating along paths on the
  torus, with awkward wrap-around cases.  Instead the winding map
  `cycles → 𝔽₂²` is shown to be onto, so its kernel has dimension `MN - 1`,
  which the independent computation `rank d₂ = MN - 1` identifies with the
  boundary space (`boundaries_eq_trivialWinding`).  The rank computation itself
  avoids bases entirely: `rank d₁ = rank d₁ᵀ` and the kernel of a coboundary is
  the line of constants, which is exactly connectivity of the torus graph and of
  its dual graph.  Crucially, *no step used `M = N`*: this is why the whole
  argument generalises to rectangular tori and yields `distance = min M N`.

Critique (Critic).
  Nothing here is vacuous: the lower bound `min M N ≤ hammingNorm z` genuinely
  uses the hypothesis `z ∉ boundaries`, and the value is attained, so
  `distance = min M N` is a two-sided statement.  The edge cases `M = 1` or
  `N = 1` are included and are not degenerate for the argument.  Nowhere is
  `decide` used on a statement depending on `M` or `N`; the only `decide` calls
  are on closed `𝔽₂` identities such as `1 + 1 = 0`.
-/
open ToricCode in
theorem solution{z : Edge M N → F2} (hz : z ∈ cycles M N)
    (hnb : z ∉ boundaries M N) : hWind M N z 0 ≠ 0 ∨ vWind M N z 0 ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hnb
  rw [boundaries_eq_trivialWinding]
  refine ⟨⟨z, hz⟩, ?_, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [phi, LinearMap.comp_apply, Submodule.subtype_apply, psi, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hcon.1, hcon.2]
  rfl
