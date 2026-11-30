-- Prove2me | Theorems.hex_ea.hex_e9.Thm_GlobalTheory_GaugeEx_BasisX_fibAt_basis
-- name    : GlobalTheory.GaugeEx.BasisX.fibAt_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:15.809128+00:00
-- url     : https://prove2.me/theorems/eae9940b-0467-5585-ad9c-72ad2531b888
-- title:
--   Basis X: fib At basis
-- statement:
--   The Basis X construction uses the fib At basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdHermitianFibreProductChangeOfBasis.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdHermitianFibreProductChangeOfBasis.lean#L67-L86

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_de.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitudeStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmulStatement
import Definitions.hex_30.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActioStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.BasisX

theorem GlobalTheory.GaugeEx.BasisX.fibAt_basis (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    (hR : Nice R) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (P : GL (Fin M) E)
    (lam : Measure (R ⊗[F] E)) (ν : Measure R) (β : R) (m : Measure (Fin 1 → Fin M → R ⊗[F] E))
    (hl : lam.IsAddHaarMeasure) (hν : ν.IsAddHaarMeasure)
    (h : FibAt R σ (Formalism.UG.cT (σ : E →+* E) (P : Matrix (Fin M) (Fin M) E) * J *
      (P : Matrix (Fin M) (Fin M) E)) (tupMeas lam 1 M) ν β m) :
    FibAt R σ J (tupMeas lam 1 M) ν β
      (modu (R ⊗[F] E) (inclR R (P : Matrix (Fin M) (Fin M) E).det) •
        m.map (lrAct ((P : Matrix (Fin M) (Fin M) E).map (inclR R)) 1)) := by sorry
