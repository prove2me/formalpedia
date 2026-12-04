-- Prove2me | Theorems.hex_e5.hex_3b.Thm_GlobalTheory_InertDCOp_mem_dc_iff
-- name    : GlobalTheory.InertDCOp.mem_dc_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:05:13.129457+00:00
-- url     : https://prove2.me/theorems/e53bb086-a081-547d-9f10-9b97dbc50f63
-- title:
--   Inert DCOp: mem dc iff
-- statement:
--   The Inert DCOp construction uses the mem dc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertDoubleCosetOperatorEqInertHeckeOperator.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertDoubleCosetOperatorEqInertHeckeOperator.lean#L21-L50

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
import Definitions.hex_09.hex_ba.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Heckebasic
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Theorems.hex_e0.hex_9f.Thm_Formalism_UG_P_mem_dc_iff
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertDCOp
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}

theorem GlobalTheory.InertDCOp.mem_dc_iff (Dv : InertDatum L n v w) (h1 : ∀ x : GAf L n, Dv.loc x ∈ Formalism.UG.GU Dv.σw n)
    (h2 : ∀ κ : GAf L n, κ ∈ Umax L n → ∀ hκ : Dv.loc κ ∈ Formalism.UG.GU Dv.σw n,
      (⟨Dv.loc κ, hκ⟩ : Formalism.UG.GU Dv.σw n) ∈ Formalism.UG.KU Dv.σw n)
    (h3 : ∀ k : GL (Fin n) (w.adicCompletion L), k ∈ Formalism.UG.GU Dv.σw n →
      ∃ x : GAf L n, TrivOutside {v} x ∧ Dv.loc x = k)
    (h4 : ∀ x y : GAf L n, TrivOutside {v} x → TrivOutside {v} y → Dv.loc x = Dv.loc y → x = y)
    {a x : GAf L n} (ha : TrivOutside {v} a) (hx : TrivOutside {v} x) :
    (⟨Dv.loc x, h1 x⟩ : Formalism.UG.GU Dv.σw n) ∈ DoubleCoset.doubleCoset (⟨Dv.loc a, h1 a⟩ : Formalism.UG.GU Dv.σw n)
        (Formalism.UG.KU Dv.σw n : Set (Formalism.UG.GU Dv.σw n)) (Formalism.UG.KU Dv.σw n : Set (Formalism.UG.GU Dv.σw n)) ↔
      ∃ k₁ ∈ InertSph.Kv L n v, ∃ k₂ ∈ InertSph.Kv L n v, x = k₁ * a * k₂ := by sorry
