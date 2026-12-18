-- Prove2me | Theorems.hex_fe.hex_12.Thm_UpperTheory_V_Z_Sym_Al_extChar
-- name    : UpperTheory.V.Z.Sym.Al.extChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:13:28.198038+00:00
-- url     : https://prove2.me/theorems/fe127d8f-c543-5eda-a144-c44d86d5a12e
-- title:
--   Al: ext Char
-- statement:
--   The Al construction uses the ext Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/ExtChar.lean#L83-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/ExtChar.lean#L83-L144

import Definitions.hex_fa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_ContCoef
import Definitions.hex_4e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMonoidExt
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Definitions.hex_e1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_ExtChar
import Theorems.hex_00.hex_25.Thm_Formalism_L2_SG_Pf_OrderedProducts_expo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL Formalism.BasicNotions
open UpperTheory.V.W (Plc Lp)
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.Al
open UpperTheory.V.Z.Sym.Al.ExtChar

theorem UpperTheory.V.Z.Sym.Al.extChar :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (χ : (Fin n → kˣ) → ℂ), (∀ d, Sig.SDom d → χ d ≠ 0) → (∀ d d', Sig.SDom d → Sig.SDom d' → χ (d * d') = χ d * χ d') →
        (∀ d u, Sig.SDom d → (∀ i, u i ∈ Hi.Uo k) → χ (d * u) = χ d) →
        ∃ ψ : Fin n → kˣ →* ℂˣ, (∀ i, ∀ u ∈ Hi.Uo k, ψ i u = 1) ∧ ∀ d, Sig.SDom d → χ d = expo ψ d := by sorry
