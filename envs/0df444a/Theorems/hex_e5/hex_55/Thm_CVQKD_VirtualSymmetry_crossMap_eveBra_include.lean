-- Prove2me | Theorems.hex_e5.hex_55.Thm_CVQKD_VirtualSymmetry_crossMap_eveBra_include
-- name    : CVQKD.VirtualSymmetry.crossMap_eveBra_include
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:30.230372+00:00
-- url     : https://prove2.me/theorems/e55593c7-bd5b-5be6-8b7c-e619a7796a4c
-- title:
--   cross Map eve Bra include (VirtualSymmetry.MeasuredFiniteBra)
-- statement:
--   In the `CVQKD.VirtualSymmetry.MeasuredFiniteBra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.VirtualSymmetry.crossMap_eveBra_include`) establishes the following result: Ordinary full optical measurement of an included finite AB operator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 12 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.crossMap_eveBra_include` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.VirtualSymmetry.crossMap_eveBra_include {M : Type*} [Fintype M] [DecidableEq M] (K : ℕ) (x : Space M) (T : TC (Blocks (CutoffIndex M K) E)) : crossMap (eveBra x) (eveBra x) (includeEve K T) = crossMap (finiteBra (fun a : CutoffIndex M K => x a.val)) (finiteBra (fun a : CutoffIndex M K => x a.val)) T`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/MeasuredFiniteBra.lean#L102-L108

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra

noncomputable section
/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.VirtualSymmetry.crossMap_eveBra_include {M : Type*} [Fintype M] [DecidableEq M]
    (K : ℕ) (x : Space M) (T : TC (Blocks (CutoffIndex M K) E)) :
    crossMap (eveBra x) (eveBra x) (includeEve K T) =
      crossMap (finiteBra (fun a : CutoffIndex M K => x a.val))
        (finiteBra (fun a : CutoffIndex M K => x a.val)) T := by sorry
