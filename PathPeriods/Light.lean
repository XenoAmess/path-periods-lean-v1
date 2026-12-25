module

@[expose] public section
noncomputable section

namespace PathPeriods.Light

def fac (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (x^(n+1)-1)*fac x n

def g (x i j : Nat) := fac x (i+j) / (fac x i * fac x j)
def phi (x p e : Nat) := (x^(p^e)-1) / (x^(p^(e-1))-1)
def width (b t : Nat) := b+t+2
def mono (m : Nat) := List.replicate (m-1) true
def skip (m : Nat) := true :: List.replicate (m-2) false

inductive Tree where
  | tip
  | put (b : Bool) (child : Tree)
  | cat (l r : Tree)

def count : Tree → Nat
  | .tip => 1
  | .put _ c => count c
  | .cat l r => count l + count r

def dep : Tree → Nat
  | .tip => 0
  | .put _ c => dep c + 1
  | .cat l _ => dep l

def dup (w z : Nat) : Tree → Nat
  | .tip => z
  | .put _ c => dup w z c
  | .cat l r => dup w z l + (dup w z r <<< (w*count l))

def mark (w z : Nat) : Tree → Nat → Nat
  | .tip,_ => 0
  | .put b c,0 => if b then dup w z c else 0
  | .put _ c,j+1 => mark w z c j
  | .cat l r,j => mark w z l j + (mark w z r j <<< (w*count l))

def matchWord (w z : Nat) : Tree → List Bool → Nat
  | .tip,[] => z
  | .tip,_::_ => 0
  | .put _ _,[] => 0
  | .put b c,d::s => if b=d then matchWord w z c s else 0
  | .cat l r,s => matchWord w z l s + (matchWord w z r s <<< (w*count l))

def row (w x : Nat) : Tree → Nat → Nat
  | .tip,_ => 1
  | .put true c,u => row w x c (u+1)
  | .put false c,u => g x (u+1) (dep c+1) * row w x c 0 -
      x^(u+1)*row w x c (u+1)
  | .cat l r,u => row w x l u + (row w x r u <<< (w*count l))

def demand (w z : Nat) (t : Tree) (a m q : Nat) :=
  if q ≤ a ∨ q = a+m+1 then dup w z t
  else if q = a+1 then 0 else mark w z t (q-a-2)

def bits (x a m : Nat) := (if x = 2 then 1 else 3)*(m*(a+m+1))+1
def cutBit (x a m : Nat) := bits x a m + (if x = 2 then 1 else 3)*(a+m+1) + 1

def batch (x a m : Nat) (t : Tree) (p e : Nat) :=
  let b := bits x a m
  let j := cutBit x a m
  let w := width b j
  let z := 2^j
  let q := p^e
  let d := (phi x p e)^((a+m+1)/q)
  let v := row w x (.put false t) a
  let u := ((z/d+1)*v &&& dup w (z-1) t) + dup w (z-2^b) t
  let req := demand w z t a m q
  let good := u ||| matchWord w z t (mono m) ||| matchWord w z t (skip m)
  (good &&& req) == req

def powers : List (Nat × Nat) :=
  [(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,1),
    (3,2),(3,3),(3,4),(3,5),(5,1),(5,2),(5,3),(7,1),(7,2),(7,3),
    (11,1),(11,2),(13,1),(13,2),(17,1),(17,2),(19,1),(19,2),(23,1),(23,2),
    (29,1),(31,1),(37,1),(41,1),(43,1),(47,1),(53,1),(59,1),(61,1),(67,1),
    (71,1),(73,1),(79,1),(83,1),(89,1),(97,1),(101,1),(103,1),(107,1),(109,1),
    (113,1),(127,1),(131,1),(137,1),(139,1),(149,1),(151,1),(157,1),(163,1),(167,1),
    (173,1),(179,1),(181,1),(191,1),(193,1),(197,1),(199,1),(211,1),(223,1),(227,1),
    (229,1),(233,1),(239,1),(241,1),(251,1),(257,1),(263,1),(269,1),(271,1),(277,1),
    (281,1),(283,1),(293,1),(307,1),(311,1),(313,1),(317,1),(331,1),(337,1),(347,1),
    (349,1),(353,1),(359,1),(367,1),(373,1),(379,1),(383,1),(389,1),(397,1),(401,1),
    (409,1),(419,1),(421,1),(431,1),(433,1),(439,1),(443,1),(449,1),(457,1),(461,1),
    (463,1),(467,1),(479,1),(487,1),(491,1),(499,1),(503,1),(509,1),(521,1),(523,1),
    (541,1)]

def selected (a m : Nat) (t : Nat × Nat) :=
  let q := t.1^t.2
  decide (q ≤ a+m+1 ∧ a < q*t.1 ∧ q ≠ a+1)

def targets (a m : Nat) := powers.filter (selected a m)

def passes (a m : Nat) (t : Tree) : Bool := (targets a m).all fun pe =>
    batch 2 a m t pe.1 pe.2 || batch 5 a m t pe.1 pe.2

def fixed : List Bool → Tree
  | [] => .tip
  | b::s => .put b (fixed s)

def free (s : List Bool) : Nat → Tree
  | 0 => fixed s
  | k+1 => .cat (.put false (free s k)) (.put true (free s k))

def few : Nat → Bool → Nat → Tree
  | 0,_,_ => .tip
  | k+1,b,0 => .put b (few k b 0)
  | k+1,b,r+1 => .cat (.put b (few k b (r+1))) (.put (!b) (few k (!b) r))

def delay : Nat → Tree → Tree
  | 0,t => t
  | i+1,t => .put false (delay i t)

/-- Among k+d+1 positions, the first plus occurs in positions 0 through d. -/
def early (k : Nat) : Nat → Tree
  | 0 => .put true (few k true 1)
  | d+1 => .cat (.put false (early k d)) (.put true (few (k+d+1) true 1))

end PathPeriods.Light
