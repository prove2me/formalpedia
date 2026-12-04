-- Prove2me | Theorems.hex_fc.hex_c8.Thm_P2M_GlobalTheory_T_exists_isRigIso_of_baseChange__a75c18b760e4
-- name    : P2M_GlobalTheory_T_exists_isRigIso_of_baseChange__a75c18b760e4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:52:19.780484+00:00
-- url     : https://prove2.me/theorems/fcc8797c-0e71-57aa-80b2-9a809d8806c6
-- title:
--   P2 M Global Theory T exists is Rig Iso of base Change  a75c18b760e4: P2 M Global Theory T exists is Rig Iso of base Change  a75c18b760e4
-- statement:
--   The P2 M Global Theory T exists is Rig Iso of base Change  a75c18b760e4 construction uses the P2 M Global Theory T exists is Rig Iso of base Change  a75c18b760e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsRigIsoOfBaseChangeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsRigIsoOfBaseChangeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChangeStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_isRigIso_of_baseChange__a75c18b760e4 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (K L : Type) [Field K] [Field L] (φ : K →+* L) (x x' : Sp K ⟶ Xo.X) (w w' : Sp L ⟶ Xo.X) (f : Fib Xo x ⟶ Fib Xo x') (g : Fib Xo w ⟶ Fib Xo w') (k : ℤ), IsBC φ f g → IsMonHom f → (∃ β, IsRigIso Xo.univ.t.G Xo.univ.t.PP (conj w w' g.left) k β) → ∃ β, IsRigIso Xo.univ.t.G Xo.univ.t.PP (conj x x' f.left) k β := by sorry

alias «GlobalTheory».«T».«exists_isRigIso_of_baseChange'» := P2M_GlobalTheory_T_exists_isRigIso_of_baseChange__a75c18b760e4
