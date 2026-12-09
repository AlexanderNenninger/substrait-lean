### odcs.read lists rules on nested fields as unread

`sverify.odcs.read` used to drop a rule on a field of an object, or of an
array's items (`required: true` on `line_item.items.sku`, say), without
listing it, so `strict=True` passed a contract whose nested fields it never
checked. Each such rule is now in `ODCSContract.unread`, with the reason "a
rule on a nested field", and `strict=True` refuses it
([#3135](https://github.com/AlexanderNenninger/substrait-lean/issues/3135)).
