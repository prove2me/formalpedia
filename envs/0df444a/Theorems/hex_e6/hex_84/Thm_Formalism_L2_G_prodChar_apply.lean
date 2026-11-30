-- Prove2me | Theorems.hex_e6.hex_84.Thm_Formalism_L2_G_prodChar_apply
-- name    : Formalism.L2.G.prodChar_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:34:55.327279+00:00
-- url     : https://prove2.me/theorems/e684a919-0767-4aa7-9a59-b46bdee53094
-- title:
--   G: prod Char apply
-- statement:
--   The G construction uses the prod Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/AtGGlob.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/AtGGlob.lean#L46-L53

import Definitions.hex_16.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SignBlockDeterminant
import Definitions.hex_04.hex_06.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_AtGGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}

theorem Formalism.L2.G.prodChar_apply {Z : Type} [CommGroup Z] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F)))
    (lam : ∀ v, v ∈ S → (Uloc v →* Z)) (Up : Subgroup (GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
    (h : ∀ v ∈ S, Up ≤ (Uloc v).comap (bc (prV (E := E) v))) (x : Up) :
    prodChar S Uloc lam Up h x =
      ∏ v ∈ S.attach, lam v.1 v.2 ⟨bc (prV (E := E) v.1) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), h v.1 v.2 x.2⟩ := by sorry
