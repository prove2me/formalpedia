-- Prove2me | Theorems.hex_e9.hex_f7.Thm_GlobalTheory_ReadingEquivGood_phiC_eq
-- name    : GlobalTheory.ReadingEquivGood.phiC_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:44:58.273138+00:00
-- url     : https://prove2.me/theorems/e9f741f6-1df9-50fd-b7e3-b149ca6f0be7
-- title:
--   Reading Equiv Good: phi C eq
-- statement:
--   The Reading Equiv Good construction uses the phi C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormReadingEquivariantGoodEmbedding.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormReadingEquivariantGoodEmbedding.lean#L85-L95

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvalInjective
import Definitions.hex_72.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormReadingEquivariantGoodEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.ReadingEquivGood
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.ReadingEquivGood.phiC_eq (T : CoreJ D) (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ) (hV : T.V ((i : ℕ) + 1) σ = Wc D i)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (f : T.R ((i : ℕ) + 1)) (h : GA D (Wc D i)) :
    phiC T hV a f h = (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) a : ℂ) * phiAt T i σ hV (T.cE ((i : ℕ) + 1) σ) f h := by sorry
