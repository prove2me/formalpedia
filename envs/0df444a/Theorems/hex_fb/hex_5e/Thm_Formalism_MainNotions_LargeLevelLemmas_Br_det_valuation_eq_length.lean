-- Prove2me | Theorems.hex_fb.hex_5e.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_det_valuation_eq_length
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.det_valuation_eq_length
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:56:18.397983+00:00
-- url     : https://prove2.me/theorems/fb5ea6be-fa45-405d-a90f-c6735dcd4dc0
-- title:
--   Br: det valuation eq length
-- statement:
--   The Br construction uses the det valuation eq length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L322-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L322-L351

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X' : Type} {n : Type} [Fintype n] [DecidableEq n] {r t : ℕ}
  (A : Subalgebra O (X' → Matrix n n O)) (π' : X')
variable (e : (n → FractionRing O) ≃ₗ[FractionRing O]
    ((Fin r → FractionRing O) × (Fin t → FractionRing O)))
  (ψρ : A → Matrix (Fin r) (Fin r) O) (ψχ : Fin t → A → O)
  (hint : ∀ (a : A) u, e (((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) *ᵥ u) =
    ((ψρ a).map (algebraMap O (FractionRing O)) *ᵥ (e u).1,
      fun c => algebraMap O (FractionRing O) (ψχ c a) * (e u).2 c))
include hint

theorem Formalism.MainNotions.LargeLevelLemmas.Br.det_valuation_eq_length (hsurj : Function.Surjective ψρ) (g m : ℕ)
    (hcard : ((g * (r + t) : ℕ) : Cardinal) < Cardinal.mk (IsLocalRing.ResidueField O))
    (P : Matrix (Fin m) (Fin g) A) :
    ∃ C : Matrix (Fin g) (Fin m) A,
      IsDiscreteValuationRing.addVal O
          (bigMat (fun a : A => (a : X' → Matrix n n O) π') (C * P)).det =
        Module.length O (LinearMap.ker (relMap O (KO O) (bigRect ψρ P))) +
          ∑ c, Module.length O (LinearMap.ker (relMap O (KO O)
            (bigRect (fun a => (Matrix.of fun _ _ : Unit => ψχ c a)) P))) := by sorry
