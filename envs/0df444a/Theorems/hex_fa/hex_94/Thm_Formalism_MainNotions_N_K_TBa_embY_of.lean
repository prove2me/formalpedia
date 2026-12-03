-- Prove2me | Theorems.hex_fa.hex_94.Thm_Formalism_MainNotions_N_K_TBa_embY_of
-- name    : Formalism.MainNotions.N.K.TBa.embY_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:54:45.253449+00:00
-- url     : https://prove2.me/theorems/fa94896d-ba0d-5b22-a286-af27f4d5770f
-- title:
--   TBa: emb Y of
-- statement:
--   The TBa construction uses the emb Y of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TwistedTargetOfInputs.lean#L72-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TwistedTargetOfInputs.lean#L72-L154

import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_89.hex_e8.Def_Formalism_AdmissibleDesigns_TwistedTargetOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] {LL : Type} [Field LL]
    {O : Type} [CommRing O] [IsDomain O] {e : FractionRing O ≃+* LL}
    {A T' GG : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group GG]
    (r : GG →* A) (χ : GG →* T'ˣ) (E : A) (Dw : Subgroup GG) (eG : ↥Dw ≃* G)
variable [TopologicalSpace LL]

theorem Formalism.MainNotions.N.K.TBa.embY_of [NoZeroSMulDivisors O A] {ιx : Type} {k mA : ℕ} (Ms : ιx → G →* Matrix (Fin k) (Fin k) LL)
    (xsA : Fin mA → ιx) (φA : TrV e (MK (O := O) A) →ₗ[LL] (Fin mA → Fin k → LL)) (hφA : Function.Injective φA)
    (heqA : ∀ g v, φA (aVG (e := e) r χ Dw eG g v) = fun a => (Ms (xsA a) g).mulVec (φA v a))
    (x₀ : ιx) (v₀ : Fin k → LL) (hv₀ : v₀ ≠ 0) (hfix : ∀ g, (Ms x₀ g).mulVec v₀ = v₀) :
    Function.Injective (embY r χ E v₀ φA) ∧
      ∀ g v, embY r χ E v₀ φA (ytVG (e := e) r χ E Dw eG g v) =
        fun a => (Ms ((Fin.cons x₀ xsA : Fin (mA + 1) → ιx) a) g).mulVec (embY r χ E v₀ φA v a) := by sorry
