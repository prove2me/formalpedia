-- Prove2me | Theorems.hex_ed.hex_df.Thm_GlobalTheory_PointEquivariance_largestSize_eq
-- name    : GlobalTheory.PointEquivariance.largestSize_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:31.439021+00:00
-- url     : https://prove2.me/theorems/eddf1539-e33c-5ff3-89aa-1ddc65096d4c
-- title:
--   Point Equivariance: largest Size eq
-- statement:
--   The Point Equivariance construction uses the largest Size eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointRationalEquivariance.lean#L45-L62

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K V) (X X' : InfinitePlace K → Matrix ι ι ℂ)
  (Φ : Submodule (𝓞 K) V ≃o Submodule (𝓞 K) V)

theorem GlobalTheory.PointEquivariance.largestSize_eq (hz : ∀ N, zl (Formalism.HermitianLatticesTheory.realize b X') (Φ N) = zl (Formalism.HermitianLatticesTheory.realize b X) N)
    (hr : ∀ N, rkK (Φ N) = rkK N) (A : Submodule (𝓞 K) V) :
    largestSize b X' (Φ A) = largestSize b X A := by sorry
