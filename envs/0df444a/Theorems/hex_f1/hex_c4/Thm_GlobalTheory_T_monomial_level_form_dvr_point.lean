-- Prove2me | Theorems.hex_f1.hex_c4.Thm_GlobalTheory_T_monomial_level_form_dvr_point
-- name    : GlobalTheory.T.monomial_level_form_dvr_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:53:11.034577+00:00
-- url     : https://prove2.me/theorems/f1c48a97-c8cd-5a0c-9b47-a35035a16bad
-- title:
--   T: monomial level form dvr point
-- statement:
--   The T construction uses the monomial level form dvr point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonomialLevelFormDvrPointStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonomialLevelFormDvrPointStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialLevelFormDvrPoint
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialLevelFormDvrPointStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monomial_level_form_dvr_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X : GMod Xo c) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ ϖ : W, Irreducible ϖ → ∀ (y : Sp W ⟶ X.X) (t : SAB H (Sp W)) (_ : SABMap t X.t y) (P : PELUnif (maximalIdeal W) t), Set.range (jK W ≫ y) ⊆ Set.range X.j → ∀ be ∈ levelForms H 1 P.D.toPre.X, IsMonomial P.D.toPre ![ϖ] ![be] → Nontrivial P.D.toPre.X → ∃ (T' : CDVR) (g : W →+* T'.V) (ϖ' : T'.V) (k : ℕ) (b' : 𝓞 c.F →+* T'.V) (a : ArcIn D l (algebraMap (𝓞 c.F) c.F) T'.V b') (e' : a.D₀.X ≃ₗ[𝓞 E] P.D.toPre.X), Function.Injective g ∧ IsLocalHom g ∧ Irreducible ϖ' ∧ 0 < k ∧ Associated (g ϖ) (ϖ' ^ k) ∧ (spMap g ≫ y) ≫ X.s = spMap b' ∧ Set.range (jK T'.V ≫ spMap g ≫ y) ⊆ Set.range X.j ∧ X.HasArcData a (Ideal.span {ϖ'}) (RingHom.id T'.V) ϖ' (spMap g ≫ y) ∧ ∀ u v, a.be u v = (k : ℤ) * be (e' u) (e' v) := by sorry
