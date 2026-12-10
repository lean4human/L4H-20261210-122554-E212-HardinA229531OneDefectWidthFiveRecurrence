import Mathlib

def HardinA229531Target.horizontal : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun j : Fin 4 => (j.castSucc, j.succ)

def HardinA229531Target.antidiagonal : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun j : Fin 4 => (j.succ, j.castSucc)

def HardinA229531Target.between : Finset (Fin 5 × Fin 5) :=
  HardinA229531Target.antidiagonal ∪
    HardinA229531Target.antidiagonal.image Prod.swap

abbrev HardinA229531Target.Row (q k : ℕ) := Fin k → Fin q

def HardinA229531Target.bondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : HardinA229531Target.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229531Target.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229531Target.Row q k → List (HardinA229531Target.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    HardinA229531Target.bondDefects V r t +
      HardinA229531Target.bondDefects H t t +
      HardinA229531Target.tailDefects H V t ts

def HardinA229531Target.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229531Target.Row q k) → ℕ
  | [] => 0
  | r :: rs =>
    HardinA229531Target.bondDefects H r r +
      HardinA229531Target.tailDefects H V r rs

/-- Each smaller colour occurs at an earlier site. -/
def HardinA229531Target.Canonical {C : Type*} [LT C] {k : ℕ}
    (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- Count row-major canonical arrays with exactly one monochromatic HDA bond. -/
def HardinA229531Target.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 5 → Fin 3 =>
    @HardinA229531Target.Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229531Target.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 5 → Fin 3 =>
    HardinA229531Target.defects HardinA229531Target.horizontal
      HardinA229531Target.between (List.ofFn fun i j => A (i, j)) = 1 ∧
    (@HardinA229531Target.Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The empirical recurrence of OEIS A229531 at all indices at least 14. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (HardinA229531Target.a (n + 14) : ℤ) =
      28 * HardinA229531Target.a (n + 13)
      - 286 * HardinA229531Target.a (n + 12)
      + 1290 * HardinA229531Target.a (n + 11)
      - 2373 * HardinA229531Target.a (n + 10)
      + 304 * HardinA229531Target.a (n + 9)
      + 3551 * HardinA229531Target.a (n + 8)
      - 2846 * HardinA229531Target.a (n + 7)
      - 546 * HardinA229531Target.a (n + 6)
      + 1308 * HardinA229531Target.a (n + 5)
      - 505 * HardinA229531Target.a (n + 4)
      + 76 * HardinA229531Target.a (n + 3)
      - 4 * HardinA229531Target.a (n + 2)
