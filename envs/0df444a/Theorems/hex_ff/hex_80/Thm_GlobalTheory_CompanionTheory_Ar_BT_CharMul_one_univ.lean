-- Prove2me | Theorems.hex_ff.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_one_univ
-- name    : GlobalTheory.CompanionTheory.Ar.BT.CharMul.one_univ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:38:32.240128+00:00
-- url     : https://prove2.me/theorems/ff80b288-80a6-5941-9ee9-65fcca652879
-- title:
--   Char Mul: one univ
-- statement:
--   The Char Mul construction uses the one univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharacterSectionMultiplicative.lean#L258-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharacterSectionMultiplicative.lean#L258-L273

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharMul
variable {R : Type} [CommRing R] [IsDomain R]
variable {T : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.BT.CharMul.one_univ (Γ : QFGroup R T) (χ : T →* Rˣ) (s : Γ(Γ.G.left, ⊤))
    (hs : Γ.HasValues s (fun t => ((χ t : Rˣ) : R))) :
    (η[Γ.G]).left.appTop s = 1 := by sorry
