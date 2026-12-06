package esmeta.ty

import esmeta.state.*
import esmeta.ty.util.Parser
import esmeta.util.*

/** AST value types */
enum AstTy extends TyElem with Lattice[AstTy] {

  /** the top element */
  case Top

  /** a simple ast type with a set of nonterminal names */
  case Simple(set: Set[String])

  /** a detailed ast type with its type name and right-hand side index */
  case Detail(name: String, idx: Int)

  /** hash code that does not change between runs. The singleton cases of an
    * enum otherwise use the identity hash code, which makes the iteration order
    * of hash sets and maps of types differ from run to run
    */
  override def hashCode: Int = this match
    case Top               => 0x41737430
    case Simple(set)       => 31 * set.hashCode + 0x41737431
    case Detail(name, idx) => 31 * (31 * name.hashCode + idx) + 0x41737432

  import AstTy.*

  /** top check */
  def isTop: Boolean = this eq Top

  /** bottom check */
  def isBottom: Boolean = this == Bot

  /** partial order/subset operator */
  def <=(that: => AstTy): Boolean = (this eq that) || (
    (this, that) match
      case (_, Top)                           => true
      case (Top, _)                           => false
      case (Detail(l, lidx), Detail(r, ridx)) => l == r && lidx == ridx
      case (Simple(ls), Detail(_, _))         => ls.isEmpty
      case (Simple(ls), Simple(rs))           => ls subsetOf rs
      case (Detail(l, lidx), Simple(rs))      => rs contains l
      case _                                  => false
  )

  /** union type */
  def ||(that: => AstTy): AstTy =
    if (this eq that) this
    else if (this <= that) that
    else if (that <= this) this
    else
      (this.names, that.names) match
        case (Inf, _) | (_, Inf) => Top
        case (Fin(ls), Fin(rs))  => Simple(ls ++ rs)

  /** intersection type */
  def &&(that: => AstTy): AstTy =
    if (this eq that) this
    else if (this <= that) this
    else if (that <= this) that
    else
      (this.names, that.names) match
        case (Inf, _)           => that
        case (_, Inf)           => this
        case (Fin(ls), Fin(rs)) => Simple(ls intersect rs)

  /** prune type */
  def --(that: => AstTy): AstTy =
    if (that.isBottom) this
    else
      (this, that) match
        case _ if this <= that            => Bot
        case (Simple(lset), Simple(rset)) => Simple(lset -- rset)
        case _                            => this

  /** get the set of type names */
  def names: BSet[String] = this match
    case Top             => Inf
    case Simple(names)   => Fin(names)
    case Detail(name, _) => Fin(Set(name))

  /** AST containment check */
  def contains(value: AstValue): Boolean =
    val AstValue(ast) = value
    this match
      case Top               => true
      case Simple(names)     => names.exists(ast.types.contains)
      case Detail(name, idx) => ast.name == name && ast.idx == idx

  /** to list of atomic AST types */
  def toAtomicTys: List[AstTy] = this match
    case Top               => List(Top)
    case Simple(names)     => names.toList.map(x => Simple(Set(x)))
    case Detail(name, idx) => List(Detail(name, idx))
}
object AstTy extends Parser.From(Parser.astTy) {
  lazy val Bot: Simple = Simple(Set())
}
