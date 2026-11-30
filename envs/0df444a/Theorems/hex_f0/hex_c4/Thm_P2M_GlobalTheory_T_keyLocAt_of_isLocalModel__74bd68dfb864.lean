-- Prove2me | Theorems.hex_f0.hex_c4.Thm_P2M_GlobalTheory_T_keyLocAt_of_isLocalModel__74bd68dfb864
-- name    : P2M_GlobalTheory_T_keyLocAt_of_isLocalModel__74bd68dfb864
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:10.518866+00:00
-- url     : https://prove2.me/theorems/f0c4760b-0de3-5c94-bc1a-11e8ddbd2a4a
-- title:
--   P2 M Global Theory T key Loc At of is Local Model  74bd68dfb864: P2 M Global Theory T key Loc At of is Local Model  74bd68dfb864
-- statement:
--   The P2 M Global Theory T key Loc At of is Local Model  74bd68dfb864 construction uses the P2 M Global Theory T key Loc At of is Local Model  74bd68dfb864 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KeyLocAtOfIsLocalModelStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KeyLocAtOfIsLocalModelStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyLocAtOfIsLocalModel
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyLocAtOfIsLocalModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_keyLocAt_of_isLocalModel__74bd68dfb864 : ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (p : HeightOneSpectrum (𝓞 K)) (a : K) (M : Matrix (Fin x.P.g) (Fin x.P.g) K), KeyPow.IsLocalModel x p a M → IsLocGen p a T.I → IsLocGen p M.det abelian₂.I → KeyLocAt x T abelian₂ p := by sorry

alias «GlobalTheory».«T».«keyLocAt_of_isLocalModel'» := P2M_GlobalTheory_T_keyLocAt_of_isLocalModel__74bd68dfb864
