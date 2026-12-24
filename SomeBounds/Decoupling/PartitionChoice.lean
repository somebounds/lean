module

public import Std

@[expose] public section

namespace SomeBounds.Decoupling

universe u v w
variable {J : Type u} {I : Type v} {B : Type w}
abbrev Choice (block : I → B) (target : J → B) :=
  (j : J) → {i : I // block i = target j}
abbrev Eligible (block : I → B) (target : J → B) :=
  {x : J → I // (∀ j, block (x j) = target j) ∧
                ∀ a b, x a = x b → a = b}

def toTuple {block : I → B} {target : J → B}
    (ht : ∀ a b, target a = target b → a = b)
    (c : Choice block target) : Eligible block target :=
  ⟨fun j => (c j).1,
   ⟨fun j => (c j).2,
    fun a b hab => ht a b (((c a).2.symm.trans (congrArg block hab)).trans (c b).2)⟩⟩

def toChoice {block : I → B} {target : J → B}
    (x : Eligible block target) : Choice block target :=
  fun j => ⟨x.1 j, x.2.1 j⟩

theorem toChoice_toTuple {block : I → B} {target : J → B}
    (ht : ∀ a b, target a = target b → a = b)
    (c : Choice block target) :
    toChoice (toTuple ht c) = c :=
  rfl

theorem toTuple_toChoice {block : I → B} {target : J → B}
    (ht : ∀ a b, target a = target b → a = b)
    (x : Eligible block target) :
    toTuple ht (toChoice x) = x :=
  rfl

end SomeBounds.Decoupling
