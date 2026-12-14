-- Prove2me | Theorems.hex_fa.hex_6e.Thm_GlobalTheory_XcSplit_approx
-- name    : GlobalTheory.XcSplit.approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:48:33.711269+00:00
-- url     : https://prove2.me/theorems/fa6e2c84-780a-55e7-92a5-2c2d99cb2f08
-- title:
--   Xc Split: approx
-- statement:
--   The Xc Split construction uses the approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeNotStable.lean#L21-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeNotStable.lean#L21-L80

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_c2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeNotStable
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_66.hex_27.Thm_PI_SplitIntLoc_Proof_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
open scoped WithZero
noncomputable section
open GlobalTheory GlobalTheory.XcSplit
open Topology

theorem GlobalTheory.XcSplit.approx {F E K : Type} [Field F] [Field E] [Algebra F E] [Field K] [Algebra F K] [Valued K ℤᵐ⁰]
    (hd : DenseRange (algebraMap F K)) (s : E ⊗[F] K ≃+* K × K) (hs : ∀ c : K, s ((1 : E) ⊗ₜ[F] c) = (c, c))
    (t : E ⊗[F] K) (r : K) (hr : r ≠ 0) :
    ∃ x : E, Valued.v ((s (x ⊗ₜ[F] (1 : K))).1 - (s t).1) < Valued.v r ∧
      Valued.v ((s (x ⊗ₜ[F] (1 : K))).2 - (s t).2) < Valued.v r := by sorry
