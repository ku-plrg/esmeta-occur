package esmeta.ty

/** operation test */
class OpTinyTest extends TyTest {
  val name: String = "tyOpTest"

  // registration
  def init: Unit = {
    checkEqual("or")(
      (ObjectT || FunctionT) -> ObjectT,
      (ReturnT || AbruptT("break")) -> (ReturnT || BreakT),
      (FunctionT || RecordT("ECMAScriptFunctionObject")) -> FunctionT,
    )

    checkEqual("and")(
      (ObjectT && FunctionT) -> FunctionT,
      (AbruptT && ReturnT) -> ReturnT,
      // a constructor keeps the (optional) Construct method in the meet
      (ConstructorT && RecordT("ECMAScriptFunctionObject")) ->
      RecordT(
        "ECMAScriptFunctionObject",
        Map("Construct" -> CloT("Record[ECMAScriptFunctionObject].Construct")),
      ),
      (
        RecordT("IdentifierReferenceRecord", "UnresolvableReferenceRecord") &&
        RecordT(
          "ReferenceRecord",
          Map("Base" -> (ESValueT || RecordT("EnvironmentRecord"))),
        )
      ) -> RecordT("IdentifierReferenceRecord"),
    )

    checkEqual("order")(
      (ReturnT <= AbruptT("break")) -> false,
    )

    // the nesting depth of list types is bounded by `ListTy.maxDepth` (2)
    def rec(ty: ValueTy): ValueTy = ValueTy(record =
      RecordTy.Elem(Map("A" -> FieldMap(Map("f" -> Binding(ty))))),
    )
    checkEqual("list depth")(
      ListT(ListT(NumberT)) -> ValueTy(list =
        ListTy.Elem(ValueTy(list = ListTy.Elem(NumberT))),
      ),
      ListT(ListT(ListT(NumberT))) -> ListT(ListT(ListT)),
      ListT(ListT(ListT(NumberT) || StrT)) -> ListT(ListT(ListT || StrT)),
      (ListT(ListT(ListT(NumberT))) || ListT(ListT(ListT(StrT)))) ->
      ListT(ListT(ListT)),
      // nesting is counted through record fields
      ListT(rec(ListT(ListT(NumberT)))) -> ListT(rec(ListT(ListT))),
      (ListT(ListT(ListT)) <= ListT(ListT(ListT(NumberT)))) -> true,
    )
  }

  init
}
