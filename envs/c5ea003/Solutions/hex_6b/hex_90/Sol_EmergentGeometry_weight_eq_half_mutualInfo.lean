-- Prove2me | solution 1 for EmergentGeometry.weight_eq_half_mutualInfo
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T22:47:42.405625+00:00
-- url     : https://prove2.me/submissions/2ce2fcb0-d875-4d54-979a-21d0bf7a7b18

-- Sol generated from Novelty/EREPRBridge.lean
import Mathlib
import Definitions.hex_6e.hex_16.Def_Novelty_EREPRBridge
import Definitions.hex_eb.hex_74.Def_Novelty_EREqualsEPR
import Definitions.hex_8a.hex_c0.Def_Novelty_EmergentGeometryEntropyCone
import Theorems.hex_15.hex_60.Thm_EmergentGeometry_cutWeight_pair_combination
import Theorems.hex_ae.hex_fa.Thm_EmergentGeometry_entropy_of_noBulk

/-!
# ER = EPR: bulk bridges are exactly boundary entanglement

Building on `Novelty.EmergentGeometryEntropyCone` (min-cut / Ryu–Takayanagi
entropies of a finite bulk geometry) and on `Novelty.EREqualsEPR` (the two-qubit
toy model), this file proves the two halves of the ER=EPR correspondence in the
toy setting:

* **Geometry from entanglement** (`weight_eq_half_mutualInfo`,
  `bulk_weights_determined_by_mutualInfo`): in a model without hidden bulk cells
  every edge weight — i.e. the entire bulk metric — is recovered from
  two-point mutual informations, `w(u,v) = I(u:v)/2`.
* **Entanglement forces a bridge** (`mutualInfo_eq_zero_of_no_bridge`,
  `bridge_of_mutualInfo_pos`): two boundary regions with positive mutual
  information *must* be joined by a positive-weight bulk path, an
  Einstein–Rosen bridge; conversely disconnected regions are unentangled
  (their entropies are exactly additive).
* **EPR ⟺ ER for a qubit pair** (`ER_EPR_correspondence`): a real two-qubit
  pure state is entangled if and only if the associated one-throat geometry,
  whose throat weight is the concurrence, contains a bulk bridge between the
  two boundary qubits.
-/

noncomputable section

open EmergentGeometry

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Boundary regions consisting of one or two cells -/









/-! ## Bulk connectivity: Einstein–Rosen bridges -/






/-! ## The single-throat geometry of a qubit pair -/





/-! ## Two-qubit states: entanglement is a bridge -/

open EmergentSpacetime







open EmergentGeometry in
theorem solution{M : HoloModel V} (h : NoBulk M) {u v : V}
    (huv : u ≠ v) :
    M.weight u v = mutualInfo M (single u) (single v) / 2 := by
  have h1 := cutWeight_pair_combination M.toBulkGraph huv
  simp only [mutualInfo, entropy_of_noBulk h]
  linarith
