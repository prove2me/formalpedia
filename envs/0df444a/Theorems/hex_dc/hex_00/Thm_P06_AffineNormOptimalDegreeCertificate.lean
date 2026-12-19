-- Prove2me | Theorems.hex_dc.hex_00.Thm_P06_AffineNormOptimalDegreeCertificate
-- name    : P06_AffineNormOptimalDegreeCertificate
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:56:10.594377+00:00
-- url     : https://prove2.me/theorems/dc007808-a46f-5ac3-a135-1f62a2866e1a
-- title:
--   Exact minimum degree for affine norm Boolean-slot certificates
-- statement:
--   For n at least one, every basis of a finite field extension of F₂ with dimension n+1 yields an affine Frobenius-norm polynomial whose coefficients descend to F₂. For some descended polynomial q, the polynomial p=q−1 is nonzero and vanishes at all Boolean inputs. There exists a semantic Boolean-slot certificate for p, measured in the combined x,z variables before substitution, of total degree exactly n, and every such certificate has total degree at least n. This is an existence and exact-degree theorem only: it does not bound the circuit size or construction time of q or the certificate.
-- source:
--   Combines public affine norm Boolean evaluation and full coefficient with the public Boolean-slot certificate theorem, plus independently proved coefficient descent and degree bounds.

import Definitions.hex_84.hex_4d.Def_P06_AffineNormOptimalCertificateModel

theorem P06_AffineNormOptimalDegreeCertificate
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat} (hn : 0 < n)
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q = P06AffineBoolean.normPolynomial b ∧
      let p : MvPolynomial (Fin n) (ZMod 2) := q - 1
      p ≠ 0 ∧ Definitions.Def_P06BooleanLift.VanishesOnBooleanPoints p ∧
      (∃ S : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n) (ZMod 2),
        Definitions.Def_P06BooleanLift.IsCertificate p S ∧ S.totalDegree = n) ∧
      (∀ T : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n) (ZMod 2),
        Definitions.Def_P06BooleanLift.IsCertificate p T → n ≤ T.totalDegree) := by sorry
