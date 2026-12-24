import Mathlib

/-!
# Fair sign histories

Average over n independent fair signs by drawing the last one after
the first n-1. The value outside the first n positions is false.
-/
noncomputable section
open Function Finset
open scoped BigOperators
namespace SomeBounds.Decoupling.Tree

abbrev Bits := ℕ → Bool
abbrev Word (n : ℕ) := Fin n → Bool

def sign (a : Bool) : ℝ := if a then 1 else -1

lemma sign_abs (a : Bool) : |sign a| = 1 := by cases a <;> norm_num [sign]
lemma sign_sq (a : Bool) : sign a * sign a = 1 := by cases a <;> norm_num [sign]

def addBit (x : Bits) (n : ℕ) (b : Bool) : Bits := update x n b

def fair : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n+1, f => fair n fun x => (f (addBit x n true) + f (addBit x n false)) / 2

lemma fair_const (n : ℕ) (c : ℝ) : fair n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fair,show (c+c)/2=c by ring]
    exact ih

lemma fair_mono {f g : Bits → ℝ} (n : ℕ) (h : ∀ x, f x ≤ g x) :
    fair n f ≤ fair n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [fair,fair]
    exact ih fun _ => div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

lemma fair_affine (n : ℕ) (a b : ℝ) (f : Bits → ℝ) :
    fair n (fun x => a * f x + b) = a * fair n f + b := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [fair,fair,← ih]
    congr 1
    funext x
    ring

def extend {n : ℕ} (a : Word n) (i : ℕ) : Bool := if h : i < n then a ⟨i,h⟩ else false

lemma snoc_extend (n : ℕ) (a : Word n) (b : Bool) :
    extend (n := n+1) (Fin.snoc (α := fun _ => Bool) a b) = addBit (extend a) n b := by
  funext i
  rcases lt_trichotomy i n with h|h|h
  · have hi : i < n+1 := by omega
    simp only [extend,addBit,update_of_ne h.ne,dite_eq_left hi,dite_eq_left h]
    exact @Fin.snoc_castSucc n (fun _ => Bool) b a ⟨i,h⟩
  · subst i
    simp only [extend,addBit,update_self,dite_eq_left (Nat.lt_succ_self n)]
    exact @Fin.snoc_last n (fun _ => Bool) b a
  · simp only [extend,addBit,update_of_ne h.ne',dite_eq_right (show ¬ i < n+1 by omega),
      dite_eq_right h.not_gt]

theorem counting (n : ℕ) (f : Bits → ℝ) :
    fair n f = (∑ a : Word n, f (extend a)) / 2^n := by
  induction n generalizing f with
  | zero =>
    have he (a : Word 0) : extend a = fun _ => false := by ext; simp [extend]
    simp [fair,he]
  | succ n ih =>
    rw [fair,ih,← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply,snoc_extend,← Finset.sum_div,Finset.sum_add_distrib]
    ring

end SomeBounds.Decoupling.Tree
end
