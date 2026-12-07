-- Prove2me | Theorems.hex_f1.hex_b9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_of_uPart_6a27b8080b81
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_of_uPart_6a27b8080b81
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:23:17.07412+00:00
-- url     : https://prove2.me/theorems/f1b91311-836c-5e05-89ae-9156627d576e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q fix of u Part 6a27b8080b81: P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q fix of u Part 6a27b8080b81
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q fix of u Part 6a27b8080b81 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit Q fix of u Part 6a27b8080b81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L284-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L284-L299

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY onPart ind)
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_of_uPart_6a27b8080b81 (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {T : Finset (Fin r)}
    {t : GAd σ J} (ht : t ∈ uPart σ J X Y T) :
    (matHom (AF F) σ J t).1 * adMat F (P σ J X Y (upTo T)) = adMat F (P σ J X Y (upTo T)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«USplit».«Q_fix_of_uPart» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_of_uPart_6a27b8080b81
