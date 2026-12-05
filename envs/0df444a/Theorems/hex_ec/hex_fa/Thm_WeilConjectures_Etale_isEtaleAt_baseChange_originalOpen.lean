-- Prove2me | Theorems.hex_ec.hex_fa.Thm_WeilConjectures_Etale_isEtaleAt_baseChange_originalOpen
-- name    : WeilConjectures.Etale.isEtaleAt_baseChange_originalOpen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:42:13.470353+00:00
-- url     : https://prove2.me/theorems/ecfa23a5-2ea6-5d81-a058-4f1df8558bf7
-- title:
--   Étaleness over $V'$ is preserved by base change to $A_3\langle t\rangle$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $A_2\to A_3$ with $A_3$ local, opens $V_2\subseteq\operatorname{Spec}A_2$ and $V_3\subseteq\operatorname{Spec}A_3$ with $V_3$ mapping into $V_2$, $j:A_2\to B_2$ and $B_2\to A_3\langle t\rangle$ compatible with $A_2\to A_3$, and $C$ a $B_2$-algebra étale over $B_2$ at every prime lying over $V_2$. Then $A_3\langle t\rangle\otimes_{B_2}C$ is étale over $A_3\langle t\rangle$ at every prime lying over $V_3'$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.FormalCoverTrivializations

theorem WeilConjectures.Etale.isEtaleAt_baseChange_originalOpen (A₂ A₃ : Type) [CommRing A₂] [CommRing A₃]
    [IsLocalRing A₃] [Algebra A₂ A₃] (V₂ : TopologicalSpace.Opens (PrimeSpectrum A₂))
    (V₃ : TopologicalSpace.Opens (PrimeSpectrum A₃))
    (hV₃ : ∀ p : PrimeSpectrum A₃, p ∈ V₃ → PrimeSpectrum.comap (algebraMap A₂ A₃) p ∈ V₂)
    (B₂ Cl : Type) [CommRing B₂] [CommRing Cl] [Algebra B₂ Cl]
    [Algebra B₂ (henselianOrigin A₃)] (j : A₂ →+* B₂)
    (hcomp : ∀ a : A₂, algebraMap B₂ (henselianOrigin A₃) (j a) =
      algebraMap A₃ (henselianOrigin A₃) (algebraMap A₂ A₃ a))
    (hV : ∀ (Q : Ideal Cl) [Q.IsPrime],
      (⟨Q.comap ((algebraMap B₂ Cl).comp j), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V₂ →
        Algebra.IsEtaleAt B₂ Q) :
    ∀ (Q : Ideal (henselianOrigin A₃ ⊗[B₂] Cl)) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin A₃)
        (henselianOrigin A₃ ⊗[B₂] Cl)))) ⟨Q, hQ⟩ ∈ originalOpen A₃ V₃ →
        Algebra.IsEtaleAt (henselianOrigin A₃) Q := by sorry
